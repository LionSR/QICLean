/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.Diamagnetic

/-!
# Quantum rotor networks with link phases

A network of quantum rotors (arXiv:2609.18969, eq. `eq:rotor`, lines 72--75) has a rotor on each
site `v` of a finite graph, with integer charge `n_v`, and the Hamiltonian
`H = Σ_v 4 E_C (n_v - n_{g,v})² - Σ_{e = (i,j)} E_e cos(φ_i - φ_j - θ_e)`.
In the charge basis the Josephson term of an edge `e` from `j` to `i` moves one pair from `j` to
`i` with amplitude `-E_e e^{-iθ_e} / 2` (eq. `eq:hop`, lines 87--92), and back with the conjugate
amplitude. As in the exact diagonalization of that source (lines 172--173), each charge is
truncated to `|n_v| ≤ N`.

We prove the following facts, which the source states from exact diagonalization only.

* The average sign `⟨s⟩ = Z(θ)/Z(0)` is at most one (line 177):
  `RotorNetwork.re_trace_exp_le`.
* The frustration rate `Δ₀(θ) = E₀(θ) - E₀(0)` is nonnegative (lines 177 and 195--197):
  `RotorNetwork.minEigenvalue_le`.
* It vanishes when the link phases are a gradient modulo `2π`, i.e. when every loop flux vanishes:
  `RotorNetwork.minEigenvalue_eq_of_gradient`.
* Conversely, within a charge sector whose configurations are connected by hops, `Δ₀ = 0` forces
  a phase rotation of the basis that absorbs every link phase, the condition `eq:cocycle` of the
  source (lines 133--137): `RotorNetwork.exists_phase_of_minEigenvalue_eq`. Hence the flux of
  every loop along which a pair can be carried around inside the sector is a multiple of `2π`
  (lines 195--197 and 243): `RotorNetwork.exists_int_flux_eq_of_minEigenvalue_eq`.

The source proves only the sign rule for the charge basis (lines 105--153); the statements on
`⟨s⟩` and `Δ₀` are read off its numerics there. The gate charges and the charging energy enter
only the diagonal and play no part, as at line 153 of the source.
-/

@[expose] public section

open scoped Matrix ComplexOrder

/-- A network of quantum rotors: the endpoints of each oriented edge (a pair hops from `tgt e` to
`src e` with amplitude `-E_e e^{-iθ_e} / 2`), the truncation `|n_v| ≤ N` of the charges, the
charging energy, the gate charges and the Josephson energies. arXiv:2609.18969, lines 72--92. -/
structure RotorNetwork (V E : Type*) where
  /-- The site a pair hops to along an edge. -/
  src : E → V
  /-- The site a pair hops from along an edge. -/
  tgt : E → V
  /-- The truncation of the charges, `|n_v| ≤ N`. -/
  N : ℕ
  /-- The charging energy `E_C`. -/
  EC : ℝ
  /-- The gate charges `n_{g,v}`. -/
  ng : V → ℝ
  /-- The Josephson energies `E_e`. -/
  EJ : E → ℝ

namespace RotorNetwork

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (R : RotorNetwork V E)

/-- A configuration of the truncated charges: `n v` encodes the charge `n v - N`. -/
abbrev Config := V → Fin (2 * R.N + 1)

/-- The charge of a site in a configuration. -/
def charge (n : R.Config) (v : V) : ℤ := (n v : ℤ) - R.N

/-- `IsHop e n m`: the configuration `m` arises from `n` by moving one pair along the edge `e`,
from `tgt e` to `src e`. -/
def IsHop (e : E) (n m : R.Config) : Prop :=
  R.charge m (R.src e) = R.charge n (R.src e) + 1 ∧
    R.charge m (R.tgt e) = R.charge n (R.tgt e) - 1 ∧
    ∀ v, v ≠ R.src e → v ≠ R.tgt e → m v = n v

instance (e : E) (n m : R.Config) : Decidable (R.IsHop e n m) := by
  unfold IsHop; infer_instance

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem not_isHop_self (e : E) (n : R.Config) : ¬ R.IsHop e n n := fun h ↦ by
  have := h.1; omega

/-- The hopping amplitude of the edge `e` from `n` to `m`, as in eq. `eq:hop` of
arXiv:2609.18969, lines 87--92. -/
noncomputable def hop (θ : E → ℝ) (e : E) (m n : R.Config) : ℂ :=
  (if R.IsHop e n m then -((R.EJ e / 2 : ℝ) : ℂ) * Complex.exp (-(θ e : ℂ) * Complex.I) else 0) +
    (if R.IsHop e m n then -((R.EJ e / 2 : ℝ) : ℂ) * Complex.exp ((θ e : ℂ) * Complex.I) else 0)

/-- The charging energy of a configuration. -/
noncomputable def chargingEnergy (n : R.Config) : ℝ :=
  4 * R.EC * ∑ v, ((R.charge n v : ℝ) - R.ng v) ^ 2

/-- The Hamiltonian of the rotor network with link phases `θ` in the truncated charge basis,
arXiv:2609.18969, eq. `eq:rotor` and eq. `eq:hop`. -/
noncomputable def hamiltonian (θ : E → ℝ) : Matrix R.Config R.Config ℂ := fun m n ↦
  (if m = n then (R.chargingEnergy n : ℂ) else 0) + ∑ e, R.hop θ e m n

omit [Fintype E] in
theorem hop_self (θ : E → ℝ) (e : E) (n : R.Config) : R.hop θ e n n = 0 := by
  simp [hop, not_isHop_self]

theorem hamiltonian_apply_self (θ : E → ℝ) (n : R.Config) :
    R.hamiltonian θ n n = R.chargingEnergy n := by
  simp [hamiltonian, hop_self]

theorem hamiltonian_apply_ne (θ : E → ℝ) {m n : R.Config} (h : m ≠ n) :
    R.hamiltonian θ m n = ∑ e, R.hop θ e m n := by
  simp [hamiltonian, h]

omit [Fintype E] in
theorem star_hop (θ : E → ℝ) (e : E) (m n : R.Config) :
    star (R.hop θ e n m) = R.hop θ e m n := by
  unfold hop
  rw [star_add]
  split_ifs <;> simp [star_mul', ← Complex.exp_conj, add_comm]

theorem isHermitian_hamiltonian (θ : E → ℝ) : (R.hamiltonian θ).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, hamiltonian, star_add, star_sum, star_hop]
  congr 1
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

omit [Fintype E] in
/-- Without link phases, the hopping amplitude is `-E_e/2` times the number of hops. -/
theorem hop_zero (e : E) (m n : R.Config) :
    R.hop 0 e m n = (((if R.IsHop e n m then -(R.EJ e / 2) else 0) +
      (if R.IsHop e m n then -(R.EJ e / 2) else 0) : ℝ) : ℂ) := by
  unfold hop
  split_ifs <;> simp

omit [Fintype E] in
theorem norm_hop_le (hEJ : ∀ e, 0 ≤ R.EJ e) (θ : E → ℝ) (e : E) (m n : R.Config) :
    ‖R.hop θ e m n‖ ≤ (if R.IsHop e n m then R.EJ e / 2 else 0) +
      (if R.IsHop e m n then R.EJ e / 2 else 0) := by
  unfold hop
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;>
    simp [Complex.norm_exp, abs_of_nonneg (hEJ e)]

theorem hamiltonian_zero_apply_ne {m n : R.Config} (h : m ≠ n) :
    R.hamiltonian 0 m n = -((∑ e, ((if R.IsHop e n m then R.EJ e / 2 else 0) +
      (if R.IsHop e m n then R.EJ e / 2 else 0)) : ℝ) : ℂ) := by
  rw [hamiltonian_apply_ne _ _ h]
  simp only [hop_zero]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

theorem hamiltonian_zero_nonpos (hEJ : ∀ e, 0 ≤ R.EJ e) {m n : R.Config} (h : m ≠ n) :
    R.hamiltonian 0 m n ≤ 0 := by
  rw [hamiltonian_zero_apply_ne _ h, Left.neg_nonpos_iff, Complex.zero_le_real]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  have := hEJ e
  split_ifs <;> linarith

theorem norm_hamiltonian_le (hEJ : ∀ e, 0 ≤ R.EJ e) (θ : E → ℝ) (m n : R.Config) :
    ‖R.hamiltonian θ m n‖ ≤ ‖R.hamiltonian 0 m n‖ := by
  by_cases h : m = n
  · subst h; rw [hamiltonian_apply_self, hamiltonian_apply_self]
  rw [hamiltonian_apply_ne _ _ h, hamiltonian_zero_apply_ne _ h, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun e _ ↦ by
      have := hEJ e; split_ifs <;> linarith)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ R.norm_hop_le hEJ θ e m n)

/-- **The average sign is at most one.** For `β ≥ 0` and nonnegative Josephson energies,
`Re Tr e^{-β H(θ)} ≤ Re Tr e^{-β H(0)}`: the average sign `⟨s⟩ = Z(θ)/Z(0)` never exceeds one,
which arXiv:2609.18969, line 177, reads off exact diagonalization. -/
theorem re_trace_exp_le (hEJ : ∀ e, 0 ≤ R.EJ e) (θ : E → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (NormedSpace.exp (-β • R.hamiltonian θ)).trace.re ≤
      (NormedSpace.exp (-β • R.hamiltonian 0)).trace.re :=
  Matrix.re_trace_exp_neg_smul_le (R.isHermitian_hamiltonian 0)
    (fun n ↦ by rw [hamiltonian_apply_self, hamiltonian_apply_self])
    (fun _ _ h ↦ R.hamiltonian_zero_nonpos hEJ h) (R.norm_hamiltonian_le hEJ θ) hβ

/-- **The frustration rate is nonnegative.** For nonnegative Josephson energies the ground
energy with link phases is at least the ground energy without them: `Δ₀(θ) ≥ 0`,
arXiv:2609.18969, lines 177 and 195--197 (stated there from exact diagonalization). -/
theorem minEigenvalue_le (hEJ : ∀ e, 0 ≤ R.EJ e) (θ : E → ℝ) :
    minEigenvalue (R.isHermitian_hamiltonian 0) ≤ minEigenvalue (R.isHermitian_hamiltonian θ) :=
  Matrix.minEigenvalue_le_minEigenvalue_of_norm_le _ _
    (fun n ↦ by rw [hamiltonian_apply_self, hamiltonian_apply_self])
    (fun _ _ h ↦ R.hamiltonian_zero_nonpos hEJ h) (R.norm_hamiltonian_le hEJ θ)

omit [DecidableEq V] [Fintype E] in
/-- A hop along `e` changes the weighted charge `Σ_v α v n_v` by `α (src e) - α (tgt e)`. -/
theorem sum_mul_charge_of_isHop (α : V → ℝ) {e : E} {n m : R.Config} (h : R.IsHop e n m) :
    ∑ v, α v * R.charge m v = ∑ v, α v * R.charge n v + α (R.src e) - α (R.tgt e) := by
  classical
  obtain ⟨hs, ht, hv⟩ := h
  have hst : R.src e ≠ R.tgt e := fun h' ↦ by rw [h'] at hs; omega
  have hd : ∀ v, (R.charge m v : ℝ) = R.charge n v + (if v = R.src e then 1 else 0) -
      (if v = R.tgt e then 1 else 0) := by
    intro v
    by_cases h1 : v = R.src e
    · subst h1; simp [hs, hst]
    by_cases h2 : v = R.tgt e
    · subst h2; simp [ht, Ne.symm hst]
    simp [h1, h2, charge, hv v h1 h2]
  simp only [hd, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The phase `e^{i Σ_v α v n_v}` of a configuration. -/
noncomputable def gaugePhase (α : V → ℝ) (n : R.Config) : ℂ :=
  Complex.exp (((∑ v, α v * R.charge n v : ℝ) : ℂ) * Complex.I)

omit [DecidableEq V] [Fintype E] in
theorem norm_gaugePhase (α : V → ℝ) (n : R.Config) : ‖R.gaugePhase α n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq V] [Fintype E] in
theorem gaugePhase_mul_star (α : V → ℝ) (m n : R.Config) :
    R.gaugePhase α m * star (R.gaugePhase α n) = Complex.exp
      ((((∑ v, α v * R.charge m v) - ∑ v, α v * R.charge n v : ℝ) : ℂ) * Complex.I) := by
  rw [gaugePhase, gaugePhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- If the link phases are a gradient modulo `2π`, `θ_e = α (tgt e) - α (src e) + 2πk_e`, the
Hamiltonian with link phases is the conjugate of the one without them by the phases
`e^{i Σ_v α v n_v}` of the configurations. arXiv:2609.18969, lines 145--151. -/
theorem hamiltonian_eq_phase_of_gradient (α : V → ℝ) (θ : E → ℝ)
    (hθ : ∀ e, ∃ k : ℤ, θ e = α (R.tgt e) - α (R.src e) + 2 * Real.pi * k) (m n : R.Config) :
    R.hamiltonian θ m n =
      R.gaugePhase α m * R.hamiltonian 0 m n * star (R.gaugePhase α n) := by
  have hexp : ∀ (x : ℝ) (k : ℤ), Complex.exp (((x + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := fun x k ↦ by
    rw [show (((x + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I) =
        (x : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  by_cases hmn : m = n
  · subst hmn
    have hdd : R.gaugePhase α m * star (R.gaugePhase α m) = 1 := by
      rw [gaugePhase_mul_star]; simp
    rw [hamiltonian_apply_self, hamiltonian_apply_self]
    linear_combination -((R.chargingEnergy m : ℂ)) * hdd
  rw [hamiltonian_apply_ne _ _ hmn, hamiltonian_apply_ne _ _ hmn,
    show ∀ S : ℂ, R.gaugePhase α m * S * star (R.gaugePhase α n) =
      S * (R.gaugePhase α m * star (R.gaugePhase α n)) from fun S ↦ by ring,
    gaugePhase_mul_star, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨k, hk⟩ := hθ e
  have h12 : ¬ (R.IsHop e n m ∧ R.IsHop e m n) := fun ⟨h1, h2⟩ ↦ by
    have := h1.1; have := h2.1; omega
  by_cases h1 : R.IsHop e n m
  · have h2 : ¬ R.IsHop e m n := fun h2 ↦ h12 ⟨h1, h2⟩
    simp only [hop, h1, h2, ite_true, ite_false, add_zero, Pi.zero_apply, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [R.sum_mul_charge_of_isHop α h1]
    rw [show (∑ v, α v * R.charge n v + α (R.src e) - α (R.tgt e) -
        ∑ v, α v * R.charge n v : ℝ) = α (R.src e) - α (R.tgt e) by ring]
    rw [show -(θ e : ℂ) * Complex.I = (((α (R.src e) - α (R.tgt e)) + 2 * Real.pi * (-k : ℤ) : ℝ)
      : ℂ) * Complex.I by rw [hk]; push_cast; ring, hexp]
  · by_cases h2 : R.IsHop e m n
    · simp only [hop, h1, h2, ite_true, ite_false, zero_add, Pi.zero_apply, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, mul_one]
      rw [R.sum_mul_charge_of_isHop α h2]
      rw [show (∑ v, α v * R.charge m v - (∑ v, α v * R.charge m v + α (R.src e) -
          α (R.tgt e)) : ℝ) = α (R.tgt e) - α (R.src e) by ring]
      rw [show (θ e : ℂ) * Complex.I = (((α (R.tgt e) - α (R.src e)) + 2 * Real.pi * k : ℝ)
        : ℂ) * Complex.I by rw [hk], hexp]
    · simp [hop, h1, h2]

/-- **Flux-free networks have no frustration.** If the link phases are a gradient modulo `2π`,
i.e. every loop flux vanishes, the ground energy does not change: `Δ₀(θ) = 0`.
arXiv:2609.18969, lines 145--151 and 195--197. -/
theorem minEigenvalue_eq_of_gradient (α : V → ℝ) (θ : E → ℝ)
    (hθ : ∀ e, ∃ k : ℤ, θ e = α (R.tgt e) - α (R.src e) + 2 * Real.pi * k) :
    minEigenvalue (R.isHermitian_hamiltonian θ) = minEigenvalue (R.isHermitian_hamiltonian 0) :=
  Matrix.minEigenvalue_eq_of_phase _ _ (R.gaugePhase α) (R.norm_gaugePhase α)
    (R.hamiltonian_eq_phase_of_gradient α θ hθ)

/-! ### Charge sectors -/

/-- The configurations of total charge `Q`. The Hamiltonian conserves the total charge. -/
abbrev Sector (Q : ℤ) := {n : R.Config // ∑ v, R.charge n v = Q}

/-- The Hamiltonian restricted to the sector of total charge `Q`. -/
noncomputable def sectorHamiltonian (θ : E → ℝ) (Q : ℤ) : Matrix (R.Sector Q) (R.Sector Q) ℂ :=
  (R.hamiltonian θ).submatrix Subtype.val Subtype.val

theorem isHermitian_sectorHamiltonian (θ : E → ℝ) (Q : ℤ) :
    (R.sectorHamiltonian θ Q).IsHermitian :=
  (R.isHermitian_hamiltonian θ).submatrix _

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Two edges along which the same hop is possible have the same endpoints. -/
theorem src_eq_of_isHop {e e' : E} {n m : R.Config} (h : R.IsHop e n m) (h' : R.IsHop e' n m) :
    R.src e' = R.src e ∧ R.tgt e' = R.tgt e := by
  obtain ⟨hs, ht, hv⟩ := h
  obtain ⟨hs', ht', hv'⟩ := h'
  have hst : R.src e ≠ R.tgt e := fun h'' ↦ by rw [h''] at hs; omega
  constructor
  · by_contra hne
    by_cases h1 : R.src e' = R.tgt e
    · rw [h1] at hs'; omega
    · have := congrArg (fun x : Fin (2 * R.N + 1) ↦ (x : ℤ) - R.N) (hv (R.src e') hne h1)
      change R.charge m (R.src e') = R.charge n (R.src e') at this
      omega
  · by_contra hne
    by_cases h1 : R.tgt e' = R.src e
    · rw [h1] at ht'; omega
    · have := congrArg (fun x : Fin (2 * R.N + 1) ↦ (x : ℤ) - R.N) (hv (R.tgt e') h1 hne)
      change R.charge m (R.tgt e') = R.charge n (R.tgt e') at this
      omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A hop and the reverse hop along two edges reverse the endpoints. -/
theorem src_eq_tgt_of_isHop {e e' : E} {n m : R.Config} (h : R.IsHop e n m)
    (h' : R.IsHop e' m n) : R.src e' = R.tgt e ∧ R.tgt e' = R.src e := by
  have h'' : R.IsHop e n m := h
  obtain ⟨hs, ht, hv⟩ := h
  obtain ⟨hs', ht', hv'⟩ := h'
  have hst : R.src e ≠ R.tgt e := fun h₀ ↦ by rw [h₀] at hs; omega
  constructor
  · by_contra hne
    by_cases h1 : R.src e' = R.src e
    · rw [h1] at hs'; omega
    · have := congrArg (fun x : Fin (2 * R.N + 1) ↦ (x : ℤ) - R.N) (hv (R.src e') h1 hne)
      change R.charge m (R.src e') = R.charge n (R.src e') at this
      omega
  · by_contra hne
    by_cases h1 : R.tgt e' = R.tgt e
    · rw [h1] at ht'; omega
    · have := congrArg (fun x : Fin (2 * R.N + 1) ↦ (x : ℤ) - R.N) (hv (R.tgt e') hne h1)
      change R.charge m (R.tgt e') = R.charge n (R.tgt e') at this
      omega

/-- In a simple network (no two edges with the same endpoints, in either orientation), the matrix
element of a hop along `e` is the single amplitude of `e`. -/
theorem hamiltonian_apply_of_isHop
    (hsimple : ∀ e e', R.src e = R.src e' → R.tgt e = R.tgt e' → e = e')
    (hanti : ∀ e e', R.src e = R.tgt e' → R.tgt e = R.src e' → False)
    (θ : E → ℝ) {e : E} {n m : R.Config} (h : R.IsHop e n m) :
    R.hamiltonian θ m n = -((R.EJ e / 2 : ℝ) : ℂ) * Complex.exp (-(θ e : ℂ) * Complex.I) := by
  have hmn : m ≠ n := fun h' ↦ R.not_isHop_self e n (h' ▸ h)
  rw [hamiltonian_apply_ne _ _ hmn, Finset.sum_eq_single e]
  · have h2 : ¬ R.IsHop e m n := fun h2 ↦ hanti e e (R.src_eq_tgt_of_isHop h h2).2.symm
      (R.src_eq_tgt_of_isHop h h2).1.symm
    simp [hop, h, h2]
  · intro e' _ hne
    have h1 : ¬ R.IsHop e' n m := fun h1 ↦ hne
      (hsimple e' e (R.src_eq_of_isHop h h1).1 (R.src_eq_of_isHop h h1).2)
    have h2 : ¬ R.IsHop e' m n := fun h2 ↦ hanti e' e (R.src_eq_tgt_of_isHop h h2).1
      (R.src_eq_tgt_of_isHop h h2).2
    simp [hop, h1, h2]
  · simp

/-- A hop in either direction gives a nonzero matrix element without link phases. -/
theorem hamiltonian_zero_ne_zero_of_isHop (hEJ : ∀ e, 0 < R.EJ e) {e : E} {n m : R.Config}
    (h : R.IsHop e n m ∨ R.IsHop e m n) : R.hamiltonian 0 n m ≠ 0 := by
  have hmn : n ≠ m := by
    rintro rfl; rcases h with h | h <;> exact R.not_isHop_self e n h
  rw [hamiltonian_zero_apply_ne _ hmn, neg_ne_zero, Complex.ofReal_ne_zero]
  refine (Finset.sum_pos' (fun e' _ ↦ by have := hEJ e'; split_ifs <;> linarith)
    ⟨e, Finset.mem_univ _, ?_⟩).ne'
  have := hEJ e
  rcases h with h | h <;> simp only [h] <;> split_ifs <;> linarith

/-- **No frustration forces a sign-free basis rotation.** In a simple network with positive
Josephson energies, suppose that the configurations of total charge `Q` are connected by hops
(every nonempty proper set of them has a hop leaving it). If the ground energy of the sector does
not change under the link phases `θ`, then there are phases `d` of the configurations with
`e^{-iθ_e} = d m · conj (d n)` for every hop from `n` to `m` along `e`: a rotation of the basis
removes every link phase, the condition `eq:cocycle` of arXiv:2609.18969, lines 133--137. -/
theorem exists_phase_of_minEigenvalue_eq (hEJ : ∀ e, 0 < R.EJ e)
    (hsimple : ∀ e e', R.src e = R.src e' → R.tgt e = R.tgt e' → e = e')
    (hanti : ∀ e e', R.src e = R.tgt e' → R.tgt e = R.src e' → False)
    (θ : E → ℝ) (Q : ℤ) [Nonempty (R.Sector Q)]
    (hconn : ∀ S : Finset (R.Sector Q), S.Nonempty → S ≠ Finset.univ →
      ∃ n ∈ S, ∃ m ∉ S, ∃ e, R.IsHop e n.val m.val ∨ R.IsHop e m.val n.val)
    (heq : minEigenvalue (R.isHermitian_sectorHamiltonian θ Q) =
      minEigenvalue (R.isHermitian_sectorHamiltonian 0 Q)) :
    ∃ d : R.Sector Q → ℂ, (∀ n, ‖d n‖ = 1) ∧ ∀ (e : E) (n m : R.Sector Q),
      R.IsHop e n.val m.val → Complex.exp (-(θ e : ℂ) * Complex.I) = d m * star (d n) := by
  have hEJ' : ∀ e, 0 ≤ R.EJ e := fun e ↦ (hEJ e).le
  obtain ⟨d, hd, hH⟩ := Matrix.exists_phase_of_minEigenvalue_eq
    (R.isHermitian_sectorHamiltonian 0 Q) (R.isHermitian_sectorHamiltonian θ Q)
    (fun n ↦ by simp only [sectorHamiltonian, Matrix.submatrix_apply, hamiltonian_apply_self])
    (fun n m h ↦ R.hamiltonian_zero_nonpos hEJ' (fun h' ↦ h (Subtype.ext h')))
    (fun n m ↦ R.norm_hamiltonian_le hEJ' θ n.val m.val)
    (fun S hS hSu ↦ by
      obtain ⟨n, hn, m, hm, e, he⟩ := hconn S hS hSu
      exact ⟨n, hn, m, hm, R.hamiltonian_zero_ne_zero_of_isHop hEJ he⟩) heq
  refine ⟨d, hd, fun e n m h ↦ ?_⟩
  have h1 := hH m n
  simp only [sectorHamiltonian, Matrix.submatrix_apply] at h1
  rw [R.hamiltonian_apply_of_isHop hsimple hanti θ h,
    R.hamiltonian_apply_of_isHop hsimple hanti 0 h] at h1
  have hE : -((R.EJ e / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; linarith [hEJ e]
  simp only [Pi.zero_apply, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    mul_one] at h1
  apply mul_left_cancel₀ hE
  rw [h1]; ring

/-- **Loop fluxes of an unfrustrated sector.** Under the hypotheses of
`exists_phase_of_minEigenvalue_eq`, let a pair be carried around a loop inside the sector: a
closed walk `walk 0, …, walk ℓ = walk 0` of configurations of charge `Q`, the `k`-th step a hop
along the edge `es k`, forward if `fwd k` and backward otherwise. Then the flux of the loop,
`Σ_k ±θ (es k)`, is a multiple of `2π`. So `Δ₀ = 0` in such a sector forces every loop flux
that a pair can circulate there to vanish modulo `2π`, as arXiv:2609.18969 states from its
numerics at lines 195--197 and 243. -/
theorem exists_int_flux_eq_of_minEigenvalue_eq (hEJ : ∀ e, 0 < R.EJ e)
    (hsimple : ∀ e e', R.src e = R.src e' → R.tgt e = R.tgt e' → e = e')
    (hanti : ∀ e e', R.src e = R.tgt e' → R.tgt e = R.src e' → False)
    (θ : E → ℝ) (Q : ℤ) [Nonempty (R.Sector Q)]
    (hconn : ∀ S : Finset (R.Sector Q), S.Nonempty → S ≠ Finset.univ →
      ∃ n ∈ S, ∃ m ∉ S, ∃ e, R.IsHop e n.val m.val ∨ R.IsHop e m.val n.val)
    (heq : minEigenvalue (R.isHermitian_sectorHamiltonian θ Q) =
      minEigenvalue (R.isHermitian_sectorHamiltonian 0 Q))
    (ℓ : ℕ) (walk : ℕ → R.Sector Q) (hclosed : walk ℓ = walk 0) (es : ℕ → E) (fwd : ℕ → Bool)
    (hstep : ∀ k < ℓ, if fwd k then R.IsHop (es k) (walk k).val (walk (k + 1)).val
      else R.IsHop (es k) (walk (k + 1)).val (walk k).val) :
    ∃ z : ℤ, ∑ k ∈ Finset.range ℓ, (if fwd k then θ (es k) else -θ (es k)) =
      2 * Real.pi * z := by
  obtain ⟨d, hd, hcoc⟩ :=
    R.exists_phase_of_minEigenvalue_eq hEJ hsimple hanti θ Q hconn heq
  have hdd : ∀ n, star (d n) * d n = 1 := fun n ↦ by
    rw [Complex.star_def, Complex.conj_mul', hd]; simp
  set s : ℕ → ℝ := fun k ↦ if fwd k then θ (es k) else -θ (es k)
  have hk : ∀ k < ℓ,
      Complex.exp (-(s k : ℂ) * Complex.I) = d (walk (k + 1)) * star (d (walk k)) := by
    intro k hkℓ
    have := hstep k hkℓ
    by_cases hf : fwd k
    · simp only [hf, ite_true] at this
      simp only [s, hf, ite_true]
      exact hcoc _ _ _ this
    · simp only [hf] at this
      simp only [s, hf, Bool.false_eq_true, ite_false]
      have hc : Complex.exp ((θ (es k) : ℂ) * Complex.I) =
          star (Complex.exp (-(θ (es k) : ℂ) * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      rw [Complex.ofReal_neg, neg_neg, hc, hcoc _ _ _ this, star_mul', star_star, mul_comm]
  have htel : ∀ j ≤ ℓ, ∏ k ∈ Finset.range j, Complex.exp (-(s k : ℂ) * Complex.I) =
      d (walk j) * star (d (walk 0)) := by
    intro j
    induction j with
    | zero => intro _; rw [Finset.prod_range_zero, mul_comm]; exact (hdd _).symm
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ih (by omega), hk j (by omega)]
      linear_combination (d (walk (j + 1)) * star (d (walk 0))) * hdd (walk j)
  have h1 := htel ℓ le_rfl
  rw [← Complex.exp_sum, hclosed, mul_comm, hdd] at h1
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨-z, ?_⟩
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at hz
  have h3 : ((∑ k ∈ Finset.range ℓ, s k : ℝ) : ℂ) = ((2 * Real.pi * (-z : ℤ) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    linear_combination -hz
  exact Complex.ofReal_injective h3

end RotorNetwork
