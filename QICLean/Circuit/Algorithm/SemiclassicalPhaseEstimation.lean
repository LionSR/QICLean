/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Algorithm.PhaseEstimation

/-!
# Semiclassical phase estimation

The inverse Fourier transform followed by a measurement can be replaced by measurements of the
qubits one at a time, each preceded by a phase correction chosen from the earlier outcomes
(Griffiths–Niu, *Semiclassical Fourier transform for quantum computation*, PRL 76 (1996) 3228;
Nielsen–Chuang, §5.2). The qubits are measured in the order `0, 1, …, t - 1`: the qubit `j` gets
the phase gate `diag(1, e^{-2πiθ})`, with `θ = ∑_{i < j} bᵢ / 2^{j-i+1}` from the outcomes `bᵢ`
of the qubits measured before it, then the Hadamard gate, and is measured. The outcome of the
qubit `j` is the bit of the estimate `k` at the site `t - 1 - j`.

This is a circuit with classical feedback: the layer measuring the qubit `j` depends on the
outcomes of the earlier layers. It is the first circuit here whose continuation `next i` in
`Circuit.step` depends on the outcome `i`. For every operator `ρ` on the control register and the
target — not only eigenvector product inputs — the Kraus operator on each branch of the
semiclassical measurements agrees with the corresponding branch of the coherent inverse Fourier
transform followed by measurement up to bit-reversing the post-measurement control register. Hence
the two instruments share the same POVM effects `Kᴴ K` and identical outcome distributions on
every input `ρ`, so the success probability and the number of calls are those of phase estimation;
the circuit has no two-qubit gates after the calls.

The proof evaluates the Kraus operator of a branch of `measureFrom` on every computational basis
vector `|x⟩ ⊗ |a⟩` (which is a product state). Along a branch with outcomes `B`, the corrected
measurement of the qubit `j` produces the entry `((H D_{θⱼ})(Bⱼ, xⱼ)) |Bⱼ⟩`, whose product over
`j` equals `(F_tᴴ)(B^rev, x)` because `k / 2^{j+1} ≡ Bⱼ/2 + θⱼ` modulo `1` for `k = ∑ⱼ Bⱼ 2^j`.
This matches the Kraus operator of `qftInv` followed by `measureLayer` with outcome `B^rev`, up to
bit-reversing the control register on the output. The general-input identity for `semiclassical`
and `circuit` follows by composing with the single-branch preparation, and the eigenvector theorem
specializes directly from `PhaseEstimation.outcomeProb_eq`.

## Main definitions

* `QuantumCircuit.PhaseEstimation.correction` — the phase correction from the earlier outcomes.
* `QuantumCircuit.PhaseEstimation.measureQubit` — the corrected measurement of one qubit.
* `QuantumCircuit.PhaseEstimation.semiclassical` — the circuit, with its readout
  `semiclassicalReadout`.
* `QuantumCircuit.PhaseEstimation.bitRevControl` — bit-reversal on the control register.
* `QuantumCircuit.PhaseEstimation.measureFromReadout`,
  `QuantumCircuit.PhaseEstimation.qftInvMeasureReadout` — readouts of the standalone semiclassical
  and coherent measurement instruments.

## Main results

* `QuantumCircuit.PhaseEstimation.kraus_measureFrom_eq_submatrix_qftInv_measure` — branch-by-branch
  Kraus-operator equivalence up to control-register bit-reversal.
* `QuantumCircuit.PhaseEstimation.measureFrom_outcomeProb_eq_qftInv_measure` — for every operator
  `ρ`, the semiclassical measurement circuit has the same outcome distribution as `qftInv`
  followed by `measureLayer`.
* `QuantumCircuit.PhaseEstimation.semiclassical_outcomeProb_eq_circuit` — for every operator `ρ`
  and every oracle `U`, `semiclassical` has the same outcome distribution as `circuit`.
* `QuantumCircuit.PhaseEstimation.semiclassical_outcomeProb_eq` — on the eigenvector input, the
  outcome `k` has the probability `|αₖ|²` of the coherent circuit.
* `QuantumCircuit.PhaseEstimation.semiclassical_accurate_prob_ge` — the success probability.
* `QuantumCircuit.PhaseEstimation.queryCount_semiclassical` — the number of calls.
-/

@[expose] public section

open Matrix ManyBody Complex
open QuantumCircuit.Qubit (encode hadamard controlled dft)

namespace QuantumCircuit

namespace PhaseEstimation

variable (t m : ℕ)

/-- The phase correction `θ = ∑_{i < j} bᵢ / 2^{j-i+1}` of the qubit `j`, from the outcomes `b`
of the qubits measured before it. -/
noncomputable def correction (b : Fin t → Fin 2) (j : Fin t) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < j), ((b i : ℕ) : ℝ) / 2 ^ ((j : ℕ) - i + 1)

/-- The phase gate `diag(1, e^{-2πiθ})` followed by the Hadamard gate. -/
noncomputable def correctedHadamard (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hadamard * diagonal fun x : Fin 2 ↦ exp (-(2 * Real.pi * I * θ * ((x : ℕ) : ℂ)))

/-- The measurement of a qubit after the phase gate `diag(1, e^{-2πiθ})` and the Hadamard gate:
the outcome `c` has the operator `|c⟩⟨c| H diag(1, e^{-2πiθ})`. -/
noncomputable def correctedMeasure (θ : ℝ) : KrausFamily (Fin 2) (Fin 2) :=
  ⟨Fin 2, fun c ↦ Matrix.single c c 1 * correctedHadamard θ⟩

/-- The corrected measurement of the control qubit `j`. -/
noncomputable def measureQubit (j : Fin t) (θ : ℝ) :
    Layer (geometry t) (Gate t m) (system t m) (system t m) :=
  Layer.single (.inl (.inl j)) (.inl ⟨Fin 2, fun c ↦ ((correctedMeasure θ).op c).submatrix
    (siteEquiv (system t m) (.inl j)) (siteEquiv (system t m) (.inl j))⟩)

/-- The outcome of the corrected measurement of a qubit. -/
def qubitOutcome {j : Fin t} {θ : ℝ} (i : (measureQubit t m j θ).Index) : Fin 2 :=
  i.1 ⟨.inl (.inl j), Finset.mem_singleton_self _⟩

/-- The corrected measurements of the qubits of `l` in order, after the outcomes `b`. -/
noncomputable def measureFrom :
    List (Fin t) → (Fin t → Fin 2) → Circuit (geometry t) (Gate t m) (system t m) (system t m)
  | [], _ => .done _
  | j :: l, b => .step (measureQubit t m j (correction t b j)) fun i ↦
      measureFrom l (Function.update b j (qubitOutcome t m i))

/-- The outcomes along a branch of `measureFrom l b`, with `b` at the qubits outside `l`. -/
noncomputable def outcomesFrom :
    (l : List (Fin t)) → (b : Fin t → Fin 2) → (measureFrom t m l b).Index → Fin t → Fin 2
  | [], b, _ => b
  | j :: l, b, p =>
    outcomesFrom l (Function.update b j (qubitOutcome t m
      (p : Σ i : (measureQubit t m j (correction t b j)).Index,
        (measureFrom t m l (Function.update b j (qubitOutcome t m i))).Index).1)) p.2

/-- Semiclassical phase estimation: the preparation, then the corrected measurements of the
qubits `0, 1, …, t - 1`. -/
noncomputable abbrev semiclassical : Circuit (geometry t) (Gate t m) (system t m) (system t m) :=
  (prepare t m).comp (measureFrom t m (List.finRange t) 0)

/-- The measured integer: the outcome of the qubit `j` is the bit at the site `t - 1 - j`. -/
noncomputable def semiclassicalReadout (p : (semiclassical t m).Index) : Fin (2 ^ t) :=
  encode t fun s ↦ outcomesFrom t m (List.finRange t) 0 ((prepare t m).compIndexEquiv _ p).2 s.rev

/-- The readout of the standalone semiclassical measurement circuit: the outcome of qubit `j`
gives bit `t - 1 - j` of the encoded integer. -/
noncomputable def measureFromReadout (q : (measureFrom t m (List.finRange t) 0).Index) :
    Fin (2 ^ t) :=
  encode t fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev

/-- The readout of the coherent inverse Fourier transform followed by computational-basis
measurement of the control register. -/
noncomputable def qftInvMeasureReadout
    (p : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index) : Fin (2 ^ t) :=
  encode t (measured t m ((qftInv t m).compIndexEquiv _ p).2.1)

/-- Bit-reversal on the control register, leaving the target register unchanged. -/
def bitRevControl : Config (system t m) ≃ Config (system t m) where
  toFun σ
    | .inl j => σ (.inl j.rev)
    | .inr u => σ (.inr u)
  invFun σ
    | .inl j => σ (.inl j.rev)
    | .inr u => σ (.inr u)
  left_inv σ := by
    funext s
    rcases s with j | u
    · exact congrArg (fun k : Fin t ↦ (σ (.inl k) : Fin 2)) (Fin.rev_rev j)
    · rfl
  right_inv σ := by
    funext s
    rcases s with j | u
    · exact congrArg (fun k : Fin t ↦ (σ (.inl k) : Fin 2)) (Fin.rev_rev j)
    · rfl

variable {t m}

/-! ### Branches -/

/-- The index of the corrected measurement with the outcome `c`. -/
private def outcomeIndex {j : Fin t} {θ : ℝ} (c : Fin 2) : (measureQubit t m j θ).Index :=
  (fun x ↦ by
    obtain ⟨y, hy⟩ := x
    obtain rfl := Finset.mem_singleton.mp hy
    exact c, fun _ ↦ ())

private theorem outcomeIndex_qubitOutcome {j : Fin t} {θ : ℝ} (i : (measureQubit t m j θ).Index) :
    outcomeIndex (qubitOutcome t m i) = i := by
  refine Prod.ext (funext fun x ↦ ?_) (funext fun _ ↦ rfl)
  obtain ⟨y, hy⟩ := x
  obtain rfl := Finset.mem_singleton.mp hy
  rfl

/-- The outcomes outside `l` are those before. -/
private theorem outcomesFrom_of_notMem : ∀ (l : List (Fin t)) (b : Fin t → Fin 2)
    (p : (measureFrom t m l b).Index) (i : Fin t), i ∉ l → outcomesFrom t m l b p i = b i
  | [], _, _, _, _ => rfl
  | j :: l, b, ⟨q, r⟩, i, hi => by
    rw [List.mem_cons, not_or] at hi
    change outcomesFrom t m l _ r i = b i
    rw [outcomesFrom_of_notMem l _ r i hi.2, Function.update_of_ne hi.1]

private theorem outcomesFrom_injective : ∀ (l : List (Fin t)), l.Nodup → ∀ (b : Fin t → Fin 2),
    Function.Injective (outcomesFrom t m l b)
  | [], _, _, _, _, _ => rfl
  | j :: l, hl, b, ⟨q, r⟩, ⟨q', r'⟩, h => by
    rw [List.nodup_cons] at hl
    have hj := congrFun h j
    change outcomesFrom t m l _ r j = outcomesFrom t m l _ r' j at hj
    rw [outcomesFrom_of_notMem l _ r j hl.1, outcomesFrom_of_notMem l _ r' j hl.1,
      Function.update_self, Function.update_self] at hj
    obtain rfl : q = q' := by
      rw [← outcomeIndex_qubitOutcome q, ← outcomeIndex_qubitOutcome q', hj]
    obtain rfl := outcomesFrom_injective l hl.2 _ h
    rfl

/-- The branch with the outcomes `B` on `l`. -/
private noncomputable def branchOf (B : Fin t → Fin 2) :
    (l : List (Fin t)) → (b : Fin t → Fin 2) → (measureFrom t m l b).Index
  | [], _ => ()
  | j :: l, b => ⟨outcomeIndex (B j), branchOf B l (Function.update b j (B j))⟩

private theorem outcomesFrom_branchOf (B : Fin t → Fin 2) : ∀ (l : List (Fin t))
    (b : Fin t → Fin 2) (i : Fin t),
    outcomesFrom t m l b (branchOf B l b) i = if i ∈ l then B i else b i
  | [], _, i => by simp [outcomesFrom]
  | j :: l, b, i => by
    change outcomesFrom t m l _ (branchOf B l _) i = _
    rw [outcomesFrom_branchOf B l _ i]
    change (if i ∈ l then B i else Function.update b j (B j) i) = _
    by_cases hi : i ∈ l
    · simp [hi]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hi, hij]

private theorem outcomesFrom_bijective :
    Function.Bijective (outcomesFrom t m (List.finRange t) 0) := by
  refine ⟨outcomesFrom_injective _ (List.nodup_finRange t) 0, fun B ↦ ⟨branchOf B _ 0, ?_⟩⟩
  funext i
  rw [outcomesFrom_branchOf]
  simp

/-! ### The state along a branch -/

/-- The product state `∏ᵢ Fᵢ(xᵢ)` of the control register. -/
private def prodState (F : Fin t → Fin 2 → ℂ) (x : Config (Qudits (Fin t) 2)) : ℂ :=
  ∏ i, F i (x i)

private theorem prodState_eq (F : Fin t → Fin 2 → ℂ) (j : Fin t) (x : Config (Qudits (Fin t) 2)) :
    prodState F x = F j (x j) * ∏ i ∈ Finset.univ.erase j, F i (x i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

/-- The amplitude `∑_y (H D_θ)(c, y) G(y)` of the outcome `c` on a qubit in the state `G`. -/
private noncomputable def beta (θ : ℝ) (c : Fin 2) (G : Fin 2 → ℂ) : ℂ :=
  ∑ y, correctedHadamard θ c y * G y

/-- The corrected measurement with outcome `c` projects the qubit `j` of a product state onto
`|c⟩`, with the amplitude `beta`. -/
private theorem measureQubit_mulVec {ev : Interpretation (Oracle (Fin 2 × Fin m))} (j : Fin t)
    (θ : ℝ) (i : (measureQubit t m j θ).Index) (u : Fin m → ℂ) (F : Fin t → Fin 2 → ℂ) :
    (measureQubit t m j θ).kraus (Interpretation.sum KrausGate.ev ev) i *ᵥ
      registerState u (prodState F) =
      registerState u (prodState (Function.update F j fun y ↦
        if y = qubitOutcome t m i then beta θ (qubitOutcome t m i) (F j) else 0)) := by
  have hk : (measureQubit t m j θ).kraus (Interpretation.sum KrausGate.ev ev) i =
      place {Sum.inl j} (((correctedMeasure θ).op (qubitOutcome t m i)).submatrix
        (siteEquiv (system t m) (.inl j)) (siteEquiv (system t m) (.inl j))) :=
    Layer.kraus_single _ _ _ i
  rw [hk, qubitGate_mulVec]
  congr 1
  funext x
  rw [prodState_eq _ j, Function.update_self]
  have hrest : ∀ b : Fin 2, ∏ a ∈ Finset.univ.erase j, F a (Function.update x j b a) =
      ∏ a ∈ Finset.univ.erase j, Function.update F j
        (fun y ↦ if y = qubitOutcome t m i then beta θ (qubitOutcome t m i) (F j) else 0) a
          (x a) := fun b ↦
    Finset.prod_congr rfl fun a hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hV : ∀ b, (correctedMeasure θ).op (qubitOutcome t m i) (x j) b =
      if x j = qubitOutcome t m i then correctedHadamard θ (qubitOutcome t m i) b else 0 := by
    intro b
    change ((Matrix.single (qubitOutcome t m i) (qubitOutcome t m i) (1 : ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) * correctedHadamard θ) (x j) b = _
    split_ifs with h
    · rw [h, Matrix.single_mul_apply_same, one_mul]
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  simp only [hV, prodState_eq _ j, Function.update_self, hrest, ite_mul, zero_mul]
  split_ifs with h
  · rw [beta, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  · simp

/-- The factors of the product state at the end of a branch of `measureFrom l b`. -/
private noncomputable def finalFactors :
    (l : List (Fin t)) → (b : Fin t → Fin 2) → (Fin t → Fin 2 → ℂ) →
      (measureFrom t m l b).Index → Fin t → Fin 2 → ℂ
  | [], _, F, _ => F
  | j :: l, b, F, p =>
    let q := (p : Σ i : (measureQubit t m j (correction t b j)).Index,
      (measureFrom t m l (Function.update b j (qubitOutcome t m i))).Index)
    finalFactors l (Function.update b j (qubitOutcome t m q.1))
      (Function.update F j fun y ↦ if y = qubitOutcome t m q.1 then
        beta (correction t b j) (qubitOutcome t m q.1) (F j) else 0) q.2

private theorem kraus_measureFrom_mulVec {ev : Interpretation (Oracle (Fin 2 × Fin m))}
    (u : Fin m → ℂ) : ∀ (l : List (Fin t)) (b : Fin t → Fin 2) (F : Fin t → Fin 2 → ℂ)
      (p : (measureFrom t m l b).Index),
      (measureFrom t m l b).kraus (Interpretation.sum KrausGate.ev ev) p *ᵥ
        registerState u (prodState F) = registerState u (prodState (finalFactors l b F p))
  | [], _, F, _ => by
    change (1 : Matrix _ _ ℂ) *ᵥ _ = _
    rw [one_mulVec]
    rfl
  | j :: l, b, F, ⟨q, r⟩ => by
    change ((measureFrom t m l _).kraus _ r * (measureQubit t m j _).kraus _ q) *ᵥ _ = _
    rw [← mulVec_mulVec, measureQubit_mulVec, kraus_measureFrom_mulVec u l _ _ r]
    rfl

/-- The correction of the qubit `j` reads only the outcomes of the qubits before it. -/
private theorem correction_congr {b b' : Fin t → Fin 2} {j : Fin t}
    (h : ∀ i < j, b i = b' i) : correction t b j = correction t b' j :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_filter.mp hi).2]

/-- Along a branch measuring the qubits of `l` in increasing order, the factor of a measured
qubit is its outcome with the amplitude of its corrected measurement. -/
private theorem finalFactors_eq : ∀ (l : List (Fin t)), l.Pairwise (· < ·) →
    ∀ (b : Fin t → Fin 2) (F : Fin t → Fin 2 → ℂ) (p : (measureFrom t m l b).Index),
      (∀ i ∉ l, finalFactors l b F p i = F i) ∧ ∀ i ∈ l, finalFactors l b F p i = fun y ↦
        if y = outcomesFrom t m l b p i then
          beta (correction t (outcomesFrom t m l b p) i) (outcomesFrom t m l b p i) (F i) else 0
  | [], _, _, _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | j :: l, hl, b, F, ⟨q, r⟩ => by
    rw [List.pairwise_cons] at hl
    have hjl : j ∉ l := fun h ↦ lt_irrefl j (hl.1 j h)
    obtain ⟨ih1, ih2⟩ := finalFactors_eq l hl.2 (Function.update b j (qubitOutcome t m q))
      (Function.update F j fun y ↦ if y = qubitOutcome t m q then
        beta (correction t b j) (qubitOutcome t m q) (F j) else 0) r
    have hB : ∀ i ∉ l, outcomesFrom t m l (Function.update b j (qubitOutcome t m q)) r i =
        Function.update b j (qubitOutcome t m q) i := outcomesFrom_of_notMem l _ r
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [List.mem_cons, not_or] at hi
      change finalFactors l _ _ r i = F i
      rw [ih1 i hi.2, Function.update_of_ne hi.1]
    · change finalFactors l _ _ r i = fun y ↦ if y = outcomesFrom t m l _ r i then
        beta (correction t (outcomesFrom t m l _ r) i) (outcomesFrom t m l _ r i) (F i) else 0
      rcases List.mem_cons.mp hi with rfl | hi
      · have hc : correction t b i = correction t (outcomesFrom t m l _ r) i :=
          correction_congr fun i' hi' ↦ by
            rw [hB i' fun h ↦ lt_asymm hi' (hl.1 i' h), Function.update_of_ne hi'.ne]
        rw [ih1 i hjl, Function.update_self, hB i hjl, Function.update_self,
          show beta (correction t b i) (qubitOutcome t m q) (F i) =
            beta (correction t (outcomesFrom t m l _ r) i) (qubitOutcome t m q) (F i) from
            congrArg (fun θ ↦ beta θ (qubitOutcome t m q) (F i)) hc]
      · rw [ih2 i hi, Function.update_of_ne (hl.1 i hi).ne']

/-! ### General-input Kraus operator equivalence -/

/-- The digits of `k = ∑ B_{i'} 2^{i'}` around the position `i`. -/
private theorem digits_split (t : ℕ) (B : Fin t → Fin 2) (i : Fin t) :
    ∑ i', ((B i' : ℕ) : ℝ) * 2 ^ (i' : ℕ) =
      2 ^ ((i : ℕ) + 1) * ((∑ i' ∈ Finset.univ.filter (i < ·),
        (B i' : ℕ) * 2 ^ ((i' : ℕ) - i - 1) : ℕ) : ℝ) + 2 ^ (i : ℕ) * ((B i : ℕ) : ℝ) +
        2 ^ ((i : ℕ) + 1) * ∑ i' ∈ Finset.univ.filter (· < i),
          ((B i' : ℕ) : ℝ) / 2 ^ ((i : ℕ) - i' + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
  have hrest : Finset.univ.filter (fun i' : Fin t ↦ ¬ i < i') =
      insert i (Finset.univ.filter (· < i)) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact ⟨fun h ↦ (eq_or_lt_of_le h), fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  rw [hrest, Finset.sum_insert (by simp)]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ i' ∈ Finset.univ.filter (fun i' : Fin t ↦ i < i'),
      ((B i' : ℕ) : ℝ) * 2 ^ (i' : ℕ) =
        2 ^ ((i : ℕ) + 1) * (((B i' : ℕ) : ℝ) * 2 ^ ((i' : ℕ) - i - 1)) := by
    intro i' hi'
    have := (Finset.mem_filter.mp hi').2
    have hle : (i : ℕ) + 1 ≤ i' := this
    rw [mul_left_comm, ← pow_add, show (i : ℕ) + 1 + ((i' : ℕ) - i - 1) = i' by omega]
  have h2 : ∀ i' ∈ Finset.univ.filter (fun i' : Fin t ↦ i' < i),
      ((B i' : ℕ) : ℝ) * 2 ^ (i' : ℕ) =
        2 ^ ((i : ℕ) + 1) * (((B i' : ℕ) : ℝ) / 2 ^ ((i : ℕ) - i' + 1)) := by
    intro i' hi'
    have := (Finset.mem_filter.mp hi').2
    have hle : (i' : ℕ) < i := this
    have hp : (2 : ℝ) ^ ((i : ℕ) + 1) = 2 ^ (i' : ℕ) * 2 ^ ((i : ℕ) - i' + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  ring

/-- The phase factor on qubit `i` from `(-1)^{Bᵢ} e^{-2πiθᵢ}` equals
`e^{-2πi (2^{t-1-i} k / 2^t)}` where `k = ⟨B^rev⟩ = ∑ B_{i'} 2^{i'}`, because
`k / 2^{i+1} ≡ Bᵢ/2 + θᵢ` modulo `1`. -/
private theorem phase_factor_eq (B : Fin t → Fin 2) (i : Fin t) :
    (-1) ^ (B i : ℕ) * exp (-(2 * Real.pi * I * correction t B i)) =
      exp (-(2 * Real.pi * I *
        (((2 ^ (t - 1 - (i : ℕ)) : ℕ) : ℂ) * ((encode t fun s ↦ B s.rev : ℕ) : ℂ)) / 2 ^ t)) := by
  set k : ℕ := ((encode t fun s ↦ B s.rev : Fin (2 ^ t)) : ℕ)
  set M : ℕ := ∑ i' ∈ Finset.univ.filter (i < ·), (B i' : ℕ) * 2 ^ ((i' : ℕ) - i - 1)
  have hk : (k : ℝ) = ∑ i', ((B i' : ℕ) : ℝ) * 2 ^ (i' : ℕ) := by
    have := Qudit.encode_apply (n := t) fun s ↦ B s.rev
    simp only [k]
    rw [this]
    push_cast
    refine Fintype.sum_equiv Fin.revPerm _ _ fun s ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  have hi : (i : ℕ) < t := i.isLt
  have hw : (2 : ℝ) ^ (t - 1 - (i : ℕ)) * k / 2 ^ t =
      M + ((B i : ℕ) : ℝ) / 2 + correction t B i := by
    have h2t : (2 : ℝ) ^ t = 2 ^ (t - 1 - (i : ℕ)) * 2 ^ ((i : ℕ) + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hk, digits_split t B i, h2t, correction]
    field_simp
    ring
  have hw' : (2 : ℂ) ^ (t - 1 - (i : ℕ)) * k / 2 ^ t =
      M + ((B i : ℕ) : ℂ) / 2 + correction t B i := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hw
    push_cast at this
    exact this
  have hB : exp (Real.pi * I * ((B i : ℕ) : ℂ)) = (-1) ^ (B i : ℕ) := by
    rcases Fin.exists_fin_two.mp ⟨B i, rfl⟩ with h | h <;> rw [h] <;> simp [Complex.exp_pi_mul_I]
  have hexp :
      -(2 * Real.pi * I *
        (((2 ^ (t - 1 - (i : ℕ)) : ℕ) : ℂ) * (k : ℂ)) / 2 ^ t) =
      -(2 * Real.pi * I * (2 ^ (t - 1 - (i : ℕ)) * k / 2 ^ t)) := by
    push_cast; ring
  rw [hexp, hw',
    show -(2 * Real.pi * I * (M + ((B i : ℕ) : ℂ) / 2 + correction t B i)) =
      -(M * (2 * Real.pi * I) + Real.pi * I * ((B i : ℕ) : ℂ) +
        2 * Real.pi * I * correction t B i) by ring,
    Complex.exp_neg, Complex.exp_neg, Complex.exp_add, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, hB]
  rcases Fin.exists_fin_two.mp ⟨B i, rfl⟩ with h | h <;> rw [h] <;> field_simp <;> norm_num

/-- Each single-qubit corrected Hadamard matrix entry matches the corresponding factor of
`F_tᴴ(B^rev, x)`. -/
private theorem correctedHadamard_eq_factor (B x : Config (Qudits (Fin t) 2)) (i : Fin t) :
    correctedHadamard (correction t B i) (B i) (x i) =
      invSqrtTwo * exp (-(2 * Real.pi * I *
        ((((x i : ℕ) * 2 ^ (t - 1 - (i : ℕ)) : ℕ) : ℂ) *
          ((encode t fun s ↦ B s.rev : ℕ) : ℂ)) / 2 ^ t)) := by
  simp only [correctedHadamard, mul_diagonal, Qubit.hadamard_apply]
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with hx | hx
  · rw [hx]
    simp
  · rw [hx]
    simp only [Fin.val_one, mul_one, Nat.cast_one, one_mul]
    rw [mul_assoc]
    congr 1
    exact phase_factor_eq B i

/-- The product of single-qubit corrected Hadamard entries over all control qubits equals the
inverse Fourier transform entry `(dft t)ᴴ (B^rev) x`. -/
private theorem prod_correctedHadamard_eq_dft_conjTranspose
    (B x : Config (Qudits (Fin t) 2)) :
    ∏ i : Fin t, correctedHadamard (correction t B i) (B i) (x i) =
      (dft t)ᴴ (fun s ↦ B s.rev) x := by
  simp_rw [correctedHadamard_eq_factor B x]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]
  have hsum :
      ∑ i : Fin t, -(2 * Real.pi * I *
        ((((x i : ℕ) * 2 ^ (t - 1 - (i : ℕ)) : ℕ) : ℂ) *
          ((encode t fun s ↦ B s.rev : ℕ) : ℂ)) / 2 ^ t) =
      -(2 * Real.pi * I *
        (((encode t x : ℕ) : ℂ) * ((encode t fun s ↦ B s.rev : ℕ) : ℂ)) / 2 ^ t) := by
    have hx : ((encode t x : ℕ) : ℂ) =
        ∑ i : Fin t, (((x i : ℕ) * 2 ^ (t - 1 - (i : ℕ)) : ℕ) : ℂ) := by
      rw [Qudit.encode_apply]
      push_cast
      rfl
    rw [hx, Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hsum, conjTranspose_apply, Qubit.dft_apply, star_mul',
    show star (invSqrtTwo ^ t) = invSqrtTwo ^ t by simp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_pow,
    map_natCast]
  ring

/-- The configuration of the target register. -/
private def target (σ : Config (system t m)) : Fin m :=
  σ (.inr ())

/-- Every computational basis vector `|σ⟩` is a product state `|control σ⟩ ⊗ |σ(target)⟩`. -/
private theorem single_eq_registerState (σ : Config (system t m)) :
    Pi.single σ (1 : ℂ) =
      registerState (fun a : Fin m ↦ if a = target σ then (1 : ℂ) else 0)
        (prodState fun i b ↦ if b = control t m σ i then (1 : ℂ) else 0) := by
  funext τ
  rw [Pi.single_apply, registerState, prodState]
  by_cases h : τ = σ
  · subst h
    simp only [ite_true]
    change (1 : ℂ) = (∏ _ : Fin t, (1 : ℂ)) * (if target τ = target τ then 1 else 0)
    simp
  · simp only [h, ite_false]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    rcases s with i | u
    · have hne : control t m τ i ≠ control t m σ i := hs
      have h0 : (∏ j : Fin t, if control t m τ j = control t m σ j then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])
      simp [h0]
    · cases u
      have hne : target τ ≠ target σ := hs
      change (0 : ℂ) = _ * (if target τ = target σ then (1 : ℂ) else 0)
      simp [hne]

/-- Exact matrix entries of the Kraus operator on branch `q` of `measureFrom`: projecting onto the
measured outcome string `B` on the control register with amplitude `(dft t)ᴴ (B^rev) (control σ)`,
and acting as the identity on the target register. -/
theorem kraus_measureFrom_apply (ev : Interpretation (Oracle (Fin 2 × Fin m)))
    (q : (measureFrom t m (List.finRange t) 0).Index) (τ σ : Config (system t m)) :
    (measureFrom t m (List.finRange t) 0).kraus (Interpretation.sum KrausGate.ev ev) q τ σ =
      if control t m τ = outcomesFrom t m (List.finRange t) 0 q ∧ τ (.inr ()) = σ (.inr ())
      then (dft t)ᴴ (fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev) (control t m σ)
      else 0 := by
  set B := outcomesFrom t m (List.finRange t) 0 q
  have hcol :
      (measureFrom t m (List.finRange t) 0).kraus (Interpretation.sum KrausGate.ev ev) q τ σ =
        ((measureFrom t m (List.finRange t) 0).kraus (Interpretation.sum KrausGate.ev ev) q *ᵥ
          Pi.single σ (1 : ℂ)) τ := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol, single_eq_registerState, kraus_measureFrom_mulVec, registerState, prodState]
  obtain ⟨-, hfac⟩ := finalFactors_eq (List.finRange t) (List.pairwise_lt_finRange t) 0
    (fun i b ↦ if b = control t m σ i then (1 : ℂ) else 0) q
  have hbeta : ∀ i : Fin t,
      beta (correction t B i) (B i) (fun b ↦ if b = control t m σ i then (1 : ℂ) else 0) =
        correctedHadamard (correction t B i) (B i) (control t m σ i) := fun i ↦ by
    simp [beta]
  by_cases h : control t m τ = B ∧ τ (.inr ()) = σ (.inr ())
  · simp only [h, and_self, ite_true]
    obtain ⟨hctrl, htgt⟩ := h
    have htgt' : target τ = target σ := htgt
    change _ * (if target τ = target σ then (1 : ℂ) else 0) = _
    simp only [htgt', ite_true, mul_one]
    rw [← prod_correctedHadamard_eq_dft_conjTranspose]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hfac i (List.mem_finRange i)]
    simpa [B] using hbeta i
  · simp only [h, ite_false]
    by_cases htgt : τ (.inr ()) = σ (.inr ())
    · have hne : control t m τ ≠ B := fun hctrl ↦ h ⟨hctrl, htgt⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have h0 : (∏ j : Fin t,
          finalFactors (List.finRange t) 0
            (fun j b ↦ if b = control t m σ j then (1 : ℂ) else 0) q j
            (control t m τ j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hfac i (List.mem_finRange i)]
        change (if control t m τ i = B i then _ else 0) = 0
        simp [hi]
      simp [h0]
    · have htgt' : target τ ≠ target σ := htgt
      change _ * (if target τ = target σ then (1 : ℂ) else 0) = 0
      simp [htgt']

/-- Exact matrix entries of the Kraus operator on branch `p` of `qftInv` followed by
`measureLayer`: projecting onto the measured outcome string `B'` on the control register with
amplitude `(dft t)ᴴ B' (control σ)`, and acting as the identity on the target register. -/
theorem kraus_qftInv_measure_apply (V : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
    (p : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index)
    (τ σ : Config (system t m)) :
    ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) p τ σ =
      if control t m τ = measured t m ((qftInv t m).compIndexEquiv _ p).2.1 ∧
          τ (.inr ()) = σ (.inr ())
      then (dft t)ᴴ (measured t m ((qftInv t m).compIndexEquiv _ p).2.1) (control t m σ)
      else 0 := by
  set E := extendConfigEquiv (Equiv.refl (Fin t ⊕ Unit)) (fun _ : Unit ↦ Fin m) (Qudits (Fin t) 2)
  have hE1 : ∀ x, (E x).1 = control t m x := fun _ ↦ rfl
  have hE2 : ((E τ).2 = (E σ).2) ↔ τ (.inr ()) = σ (.inr ()) :=
    ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩
  rw [Circuit.kraus_comp, Circuit.kraus_ofLayer, Matrix.mul_apply]
  simp only [measure_entry, kraus_qftInv, submatrix_apply, kroneckerMap_apply]
  rw [Finset.sum_eq_single τ]
  · change (if τ = τ ∧ control t m τ = measured t m ((qftInv t m).compIndexEquiv _ p).2.1
        then (1 : ℂ) else 0) *
      ((dft t)ᴴ (E τ).1 (E σ).1 * if (E τ).2 = (E σ).2 then 1 else 0) = _
    simp only [true_and, hE1, hE2]
    by_cases hctrl : control t m τ = measured t m ((qftInv t m).compIndexEquiv _ p).2.1 <;>
      by_cases htgt : τ (.inr ()) = σ (.inr ()) <;>
      simp [hctrl, htgt]
  · intro ρ _ hρ
    simp [Ne.symm hρ]
  · simp

/-- **Semiclassical QFT Kraus identity:** on every branch `q` of `measureFrom` and the matching
branch `p` of `qftInv` followed by `measureLayer` (whose measured bit string is the bit-reversal
of `q`'s outcomes), the two Kraus operators agree up to bit-reversing the post-measurement control
register (Griffiths–Niu, PRL 76 (1996) 3228). -/
theorem kraus_measureFrom_eq_submatrix_qftInv_measure
    (V : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
    (q : (measureFrom t m (List.finRange t) 0).Index)
    (p : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index)
    (hp : measured t m ((qftInv t m).compIndexEquiv _ p).2.1 =
      fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev) :
    (measureFrom t m (List.finRange t) 0).kraus
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) q =
      (((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) p).submatrix
        (bitRevControl t m) (Equiv.refl _) := by
  ext τ σ
  have h1 := kraus_measureFrom_apply (Oracle.ev V) q τ σ
  have h2 := kraus_qftInv_measure_apply V p (bitRevControl t m τ) σ
  rw [submatrix_apply, Equiv.refl_apply, h1, h2]
  have hctrl :
      (control t m (bitRevControl t m τ) = fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev) ↔
        control t m τ = outcomesFrom t m (List.finRange t) 0 q := by
    constructor
    · intro h
      funext s
      have hs := congrFun h s.rev
      simp only [control, bitRevControl, Equiv.coe_fn_mk, Fin.rev_rev] at hs
      exact (congrArg (fun k : Fin t ↦ (τ (.inl k) : Fin 2)) (Fin.rev_rev s)).symm.trans hs
    · intro h
      funext s
      simpa [control, bitRevControl] using congrFun h s.rev
  have htgt : (bitRevControl t m τ) (.inr ()) = τ (.inr ()) := rfl
  simp only [hp, hctrl, htgt]

/-- Left row-permutation of a matrix preserves `Kᴴ K`, hence preserves `tr(K ρ Kᴴ)`. -/
private theorem submatrix_conjTranspose_mul_self {α : Type*} [Fintype α]
    (K : Matrix α α ℂ) (e : α ≃ α) :
    (K.submatrix e (Equiv.refl _))ᴴ * K.submatrix e (Equiv.refl _) = Kᴴ * K := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Equiv.coe_refl,
    Matrix.submatrix_id_id]

/-- Left row-permutation of a Kraus operator preserves `Re tr(K ρ Kᴴ)` for every operator `ρ`. -/
private theorem re_trace_submatrix_mul_conjTranspose {α : Type*} [Fintype α]
    (K ρ : Matrix α α ℂ) (e : α ≃ α) :
    (K.submatrix e (Equiv.refl _) * ρ * (K.submatrix e (Equiv.refl _))ᴴ).trace.re =
      (K * ρ * Kᴴ).trace.re := by
  have htr :
      (K.submatrix e (Equiv.refl _) * ρ * (K.submatrix e (Equiv.refl _))ᴴ).trace =
        (K * ρ * Kᴴ).trace := by
    rw [Matrix.trace_mul_cycle, submatrix_conjTranspose_mul_self, ← Matrix.trace_mul_cycle]
  exact congrArg Complex.re htr

/-- **POVM-effect equivalence:** on matching branches, the semiclassical measurement circuit and
`qftInv` followed by `measureLayer` have the same POVM effect `Kᴴ K`. -/
theorem kraus_measureFrom_conjTranspose_mul_self_eq
    (V : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
    (q : (measureFrom t m (List.finRange t) 0).Index)
    (p : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index)
    (hp : measured t m ((qftInv t m).compIndexEquiv _ p).2.1 =
      fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev) :
    ((measureFrom t m (List.finRange t) 0).kraus
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) q)ᴴ *
      (measureFrom t m (List.finRange t) 0).kraus
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) q =
      (((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) p)ᴴ *
        ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) p := by
  rw [kraus_measureFrom_eq_submatrix_qftInv_measure V q p hp, submatrix_conjTranspose_mul_self]

/-! ### General-input outcome distributions -/

private theorem measureFromReadout_bijective :
    Function.Bijective (measureFromReadout t m) := by
  have h₂ : Function.Bijective fun B : Fin t → Fin 2 ↦ fun s : Fin t ↦ B s.rev :=
    (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))).bijective
  exact (encode t).bijective.comp (h₂.comp outcomesFrom_bijective)

private theorem qftInvMeasureReadout_bijective :
    Function.Bijective (qftInvMeasureReadout t m) := by
  obtain ⟨hu⟩ := nonempty_unique_index_qftInv (t := t) (m := m)
  let e : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index ≃ Fin (2 ^ t) :=
    ((qftInv t m).compIndexEquiv _).trans ((Equiv.uniqueProd _ _).trans
      ((Equiv.sigmaEquivProd (measureLayer t m).Index Unit).trans
        ((Equiv.prodPUnit _).trans (measuredEquiv.trans (encode t)))))
  have he : qftInvMeasureReadout t m = e := funext fun _ ↦ rfl
  rw [he]
  exact e.bijective

private theorem semiclassicalReadout_bijective :
    Function.Bijective (semiclassicalReadout t m) := by
  obtain ⟨hu⟩ := nonempty_unique_index_prepare (t := t) (m := m)
  have h₁ : Function.Bijective fun p : (semiclassical t m).Index ↦
      ((prepare t m).compIndexEquiv _ p).2 :=
    (((prepare t m).compIndexEquiv _).trans (Equiv.uniqueProd _ _)).bijective
  exact measureFromReadout_bijective.comp h₁

/-- **Semiclassical inverse Fourier measurement equivalence (Griffiths–Niu, PRL 76 (1996) 3228):**
for every operator `ρ` on the control register and the target and every outcome `k`, measuring the
control qubits one at a time with classical phase feedback has the same outcome probability as
applying `qftInv` and then measuring the control register. -/
theorem measureFrom_outcomeProb_eq_qftInv_measure
    (V : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
    (ρ : Matrix (Config (system t m)) (Config (system t m)) ℂ) (k : Fin (2 ^ t)) :
    (measureFrom t m (List.finRange t) 0).outcomeProb
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) (measureFromReadout t m) ρ k =
      ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).outcomeProb
        (Interpretation.sum KrausGate.ev (Oracle.ev V)) (qftInvMeasureReadout t m) ρ k := by
  obtain ⟨q, rfl⟩ := (measureFromReadout_bijective (t := t) (m := m)).2 k
  obtain ⟨p, hp⟩ := (qftInvMeasureReadout_bijective (t := t) (m := m)).2 (measureFromReadout t m q)
  have hmeas : measured t m ((qftInv t m).compIndexEquiv _ p).2.1 =
      fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev :=
    (encode t).injective hp
  have hq_prob :
      (measureFrom t m (List.finRange t) 0).outcomeProb
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) (measureFromReadout t m) ρ
          (measureFromReadout t m q) =
        (measureFrom t m (List.finRange t) 0).prob
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) ρ q := by
    rw [Circuit.outcomeProb, Finset.sum_eq_single q
      (fun q' hq' hne ↦ absurd
        ((measureFromReadout_bijective (t := t) (m := m)).1 (Finset.mem_filter.mp hq').2) hne)
      (by simp)]
  have hp_prob :
      ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).outcomeProb
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) (qftInvMeasureReadout t m) ρ
          (measureFromReadout t m q) =
        ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).prob
          (Interpretation.sum KrausGate.ev (Oracle.ev V)) ρ p := by
    rw [← hp, Circuit.outcomeProb, Finset.sum_eq_single p
      (fun p' hp' hne ↦ absurd
        ((qftInvMeasureReadout_bijective (t := t) (m := m)).1 (Finset.mem_filter.mp hp').2) hne)
      (by simp)]
  rw [hq_prob, hp_prob, Circuit.prob, Circuit.prob,
    kraus_measureFrom_eq_submatrix_qftInv_measure V q p hmeas,
    re_trace_submatrix_mul_conjTranspose]

/-- **General-input semiclassical phase estimation (Griffiths–Niu, PRL 76 (1996) 3228;
Nielsen–Chuang, §5.2):** for every oracle `U`, every operator `ρ` on the control register and the
target, and every outcome `k`, semiclassical phase estimation has the same outcome probability as
coherent phase estimation. -/
theorem semiclassical_outcomeProb_eq_circuit (U : Matrix (Fin m) (Fin m) ℂ)
    (ρ : Matrix (Config (system t m)) (Config (system t m)) ℂ) (k : Fin (2 ^ t)) :
    (semiclassical t m).outcomeProb
        (Interpretation.sum KrausGate.ev (Oracle.ev (controlled U)))
        (semiclassicalReadout t m) ρ k =
      (circuit t m).outcomeProb
        (Interpretation.sum KrausGate.ev (Oracle.ev (controlled U)))
        (readout t m) ρ k := by
  let ev : Interpretation (Gate t m) := Interpretation.sum KrausGate.ev (Oracle.ev (controlled U))
  obtain ⟨p, rfl⟩ := (semiclassicalReadout_bijective (t := t) (m := m)).2 k
  obtain ⟨r, hr⟩ := (readout_bijective (t := t) (m := m)).2 (semiclassicalReadout t m p)
  obtain ⟨hup⟩ := nonempty_unique_index_prepare (t := t) (m := m)
  obtain ⟨huq⟩ := nonempty_unique_index_qftInv (t := t) (m := m)
  set p1 := ((prepare t m).compIndexEquiv _ p).1
  set q := ((prepare t m).compIndexEquiv _ p).2
  set r1 := ((unitary t m).compIndexEquiv _ r).1
  set r2 := ((unitary t m).compIndexEquiv _ r).2
  set r11 := ((prepare t m).compIndexEquiv _ r1).1
  set r12 := ((prepare t m).compIndexEquiv _ r1).2
  let pm : ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).Index :=
    ((qftInv t m).compIndexEquiv _).symm (r12, r2)
  have hmeas : measured t m ((qftInv t m).compIndexEquiv _ pm).2.1 =
      fun s ↦ outcomesFrom t m (List.finRange t) 0 q s.rev := by
    have hpm : ((qftInv t m).compIndexEquiv _ pm).2 = r2 := by
      simp [pm]
    rw [hpm]
    exact (encode t).injective hr
  have hk_semi :
      (semiclassical t m).kraus ev p =
        (((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus ev pm *
          (prepare t m).kraus ev r11).submatrix (bitRevControl t m) (Equiv.refl _) := by
    have hp1 : p1 = r11 := Subsingleton.elim p1 r11
    rw [Circuit.kraus_comp]
    change (measureFrom t m (List.finRange t) 0).kraus ev q * (prepare t m).kraus ev p1 = _
    rw [hp1, kraus_measureFrom_eq_submatrix_qftInv_measure (controlled U) q pm hmeas]
    ext τ σ
    simp only [Matrix.mul_apply, submatrix_apply, Equiv.refl_apply]
    rfl
  have hk_coh :
      (circuit t m).kraus ev r =
        ((qftInv t m).comp (Circuit.ofLayer (measureLayer t m))).kraus ev pm *
          (prepare t m).kraus ev r11 := by
    rw [Circuit.kraus_comp, Circuit.kraus_comp]
    change (Circuit.ofLayer (measureLayer t m)).kraus ev r2 *
        ((qftInv t m).kraus ev r12 * (prepare t m).kraus ev r11) = _
    rw [← Matrix.mul_assoc]
    congr 1
    rw [Circuit.kraus_comp]
    simp [pm]
  have hp_prob :
      (semiclassical t m).outcomeProb ev (semiclassicalReadout t m) ρ
          (semiclassicalReadout t m p) =
        (semiclassical t m).prob ev ρ p := by
    rw [Circuit.outcomeProb, Finset.sum_eq_single p
      (fun p' hp' hne ↦ absurd
        ((semiclassicalReadout_bijective (t := t) (m := m)).1 (Finset.mem_filter.mp hp').2) hne)
      (by simp)]
  have hr_prob :
      (circuit t m).outcomeProb ev (readout t m) ρ (semiclassicalReadout t m p) =
        (circuit t m).prob ev ρ r := by
    rw [← hr, Circuit.outcomeProb, Finset.sum_eq_single r
      (fun r' hr' hne ↦ absurd
        ((readout_bijective (t := t) (m := m)).1 (Finset.mem_filter.mp hr').2) hne)
      (by simp)]
  rw [hp_prob, hr_prob, Circuit.prob, Circuit.prob, hk_semi, hk_coh,
    re_trace_submatrix_mul_conjTranspose]

/-- Semiclassical phase estimation has the outcome distribution of phase estimation: on the
input `|0…0⟩ ⊗ u` for an eigenvector `U u = e^{2πiφ} u` of norm `1`, the outcome `k` has the
probability `|αₖ|²` (Griffiths–Niu; Nielsen–Chuang, eq. (5.24)). -/
theorem semiclassical_outcomeProb_eq {U : Matrix (Fin m) (Fin m) ℂ} {u : Fin m → ℂ}
    (hu : star u ⬝ᵥ u = 1) {φ : ℝ} (huφ : U *ᵥ u = exp (2 * Real.pi * I * φ) • u)
    (k : Fin (2 ^ t)) :
    (semiclassical t m).outcomeProb (Interpretation.sum KrausGate.ev (Oracle.ev (controlled U)))
      (semiclassicalReadout t m) (vecMulVec (input t m u) (star (input t m u))) k =
      ‖amplitude t φ k‖ ^ 2 := by
  rw [semiclassical_outcomeProb_eq_circuit, outcomeProb_eq hu huφ]

/-- Semiclassical phase estimation with `t = n + ⌈log₂(2 + 1/(2ε))⌉` control qubits returns an
estimate within `2^{-n}` of `φ` modulo `1` with probability at least `1 - ε`. -/
theorem semiclassical_accurate_prob_ge (U : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℂ)
    (hu : star u ⬝ᵥ u = 1) (φ : ℝ) (huφ : U *ᵥ u = exp (2 * Real.pi * I * φ) • u) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) (ht : t = n + ⌈Real.logb 2 (2 + 1 / (2 * ε))⌉₊) :
    1 - ε ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ t) ↦
        |(k : ℝ) / 2 ^ t - φ - round ((k : ℝ) / 2 ^ t - φ)| ≤ 1 / 2 ^ n),
      (semiclassical t m).outcomeProb
        (Interpretation.sum KrausGate.ev (Oracle.ev (controlled U)))
        (semiclassicalReadout t m) (vecMulVec (input t m u) (star (input t m u))) k := by
  simp only [semiclassical_outcomeProb_eq hu huφ]
  exact one_sub_le_sum_norm_sq_amplitude φ n hε ht

/-- Semiclassical phase estimation calls the oracle `2^t - 1` times. -/
theorem queryCount_semiclassical : (semiclassical t m).queryCount = 2 ^ t - 1 := by
  have h : ∀ (l : List (Fin t)) (b : Fin t → Fin 2), (measureFrom t m l b).total
      (fun _ _ L ↦ L.cellCost fun _ _ _ g ↦ Oracle.callCount g) = 0 := fun l b ↦ by
    refine Circuit.queryCount_eq_zero ?_
    induction l generalizing b with
    | nil => trivial
    | cons j l ih => exact ⟨Layer.cellCost_single _ _ _, fun _ ↦ ih _⟩
  rw [Circuit.queryCount, Circuit.total_comp_of_isUnbranched _ isUnbranched_prepare
    ⟨nonempty_unique_index_prepare.some.default⟩, h, add_zero, ← Circuit.queryCount,
    queryCount_prepare]

end PhaseEstimation

end QuantumCircuit
