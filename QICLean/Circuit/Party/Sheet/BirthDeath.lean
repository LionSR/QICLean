/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Party.Sheet.Placement
public import QICLean.Circuit.Party.Syntax.Word
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Births and deaths of a sheet between two parties

Lemma 6.5 of the polynomial-PEPS manuscript asserts that a homogeneous birth is a bounded change
involving only `P∘` and `Q∘`. Let `T` be owned by `P∘`, `E` disjoint from `T` (the environment),
and let `P∘` own every site of `U = Λ ∖ (T ∪ E)`; `E` may contain further sites of `P∘`. Let
splitting data `σ` give an isometry `V` from `U` to `B_T B_E` and a unit vector `s` on `T B_T`.
The birth supplies the normalized pair state `s` on a fresh copy of `T` held by `Q∘` and a fresh
`B_T` held by `P∘`, and then applies at `P∘` the contraction `Vᴴ (1_{B_T} ⊗ K)` with
`K = ⟨s| (1_T ⊗ V)` from `B_T`, `T` and `U` to `U`, the identity on the sites of `E` that `P∘`
owns; the copy of `T` held by `P∘` before the birth leaves `P∘`. The manuscript applies the
contraction `⟨s| (1_T ⊗ V)` before the pair source; it acts on other factors than the source, so
here it is applied with `Vᴴ` after it. The operator of the word, read in the canonical
coordinates of the two sheets, is the canonical map `𝐁 = 1_E ⊗ Kᴴ K` of the splitting data
(`Sheet.op_birthWord`).

The death is the adjoint of the birth: the adjoint local operations, then the normalized pair
effect `⟨s|` in place of the pair source. Since `𝐁` is Hermitian its operator is again `𝐁`
(`Sheet.op_deathChain`). The case `Q∘ = P∘` is in `Sheet/PrivateBirthDeath`.

## Main definitions

* `QuantumCircuit.Party.Sheet.birthWord`, `QuantumCircuit.Party.Sheet.deathChain`.

## Main results

* `QuantumCircuit.Party.Sheet.op_birthWord`, `QuantumCircuit.Party.Sheet.isAllowed_birthWord`,
  `QuantumCircuit.Party.Sheet.usesOnly_birthWord`,
  `QuantumCircuit.Party.Sheet.sourceCount_birthWord`.
* `QuantumCircuit.Party.Sheet.op_deathChain`, `QuantumCircuit.Party.Sheet.isAllowed_deathChain`,
  `QuantumCircuit.Party.Sheet.usesOnly_deathChain`,
  `QuantumCircuit.Party.Sheet.forallGate_isRight_deathChain`,
  `QuantumCircuit.Party.Sheet.numGates_deathChain`.
* `QuantumCircuit.Party.Sheet.norm_birthPartyMatrix_le_one`,
  `QuantumCircuit.Party.Sheet.sum_birthPartyMatrix_mul`.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Lemma 6.5 `lem:birth`, `05-frames.tex`,
  lines 396–447; allowed monomials, `04-compression.tex`, lines 32–35.
* One-dimensional note, Lemma `lem:birth`, `part2b_mps_protocol.tex`, lines 70–94.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker Matrix.Norms.L2Operator

namespace QuantumCircuit.Party

namespace Sheet

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [DecidableEq P] {q : ℕ}

/-! ### The kernel of a birth -/

section Kernel

variable {T U BT BE : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
  [Fintype BT] [DecidableEq BT] [Fintype BE] [DecidableEq BE]

/-- The contraction applied at `P∘` in a birth after the pair source: `Vᴴ (1_{B_T} ⊗ K)`.
Source: `05-frames.tex`, lines 416–420. -/
noncomputable def birthPartyMatrix (V : Matrix (BT × BE) U ℂ) (s : T × BT → ℂ) :
    Matrix U (BT × (T × U)) ℂ :=
  Vᴴ * ((1 : Matrix BT BT ℂ) ⊗ₖ birthKernel V s)

omit [DecidableEq BE] in
/-- The contraction of a birth at `P∘` is a contraction. -/
theorem norm_birthPartyMatrix_le_one {V : Matrix (BT × BE) U ℂ} (hV : V.IsIsometry)
    {s : T × BT → ℂ} (hs : star s ⬝ᵥ s = 1) : ‖birthPartyMatrix V s‖ ≤ 1 := by
  classical
  exact l2_opNorm_mul_le_one _ _ ((l2_opNorm_conjTranspose V).trans_le hV.l2_opNorm_le_one)
    ((l2_opNorm_one_kronecker_le _).trans (norm_birthKernel_le_one hV hs))

omit [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] [DecidableEq BE] in
/-- **Preparing `s` and applying the contraction gives `Kᴴ K`.** Summed against the prepared
vector `s` at the first copy `t'` of `T`, the contraction at `P∘` is `Kᴴ K`. -/
theorem sum_birthPartyMatrix_mul (V : Matrix (BT × BE) U ℂ) (s : T × BT → ℂ) (t' : T) (u : U)
    (tu : T × U) :
    ∑ b, birthPartyMatrix V s u (b, tu) * s (t', b) =
      ((birthKernel V s)ᴴ * birthKernel V s) (t', u) tu := by
  have hl : ∀ b, birthPartyMatrix V s u (b, tu) =
      ∑ be, star (V (b, be) u) * birthKernel V s be tu := fun b ↦ by
    simp only [birthPartyMatrix, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
      Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single b fun b' hb ↦ by simp [one_apply_ne hb]]
    simp
  simp only [hl, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun be _ ↦ ?_
  simp only [birthKernel, of_apply, star_sum, star_mul, star_star, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

end Kernel

/-! ### The birth -/

section Birth

variable {S : Sheet ι P} {T E : Finset ι} {P₀ Q : P}

/-- In a birth, a party other than `P∘` and `Q∘` has after the birth the basis it has in the
system with a fresh pair of factors added at `Q∘` and `P∘`. -/
theorem birth_system_eq (hTP : ∀ x ∈ T, S.owner x = P₀) (hQP : Q ≠ P₀) {r : P}
    (hrQ : r ≠ Q) (hrP : r ≠ P₀) :
    (S.changeOwner T Q).system q r =
      addPair (S.system q) hQP (RegionConfig (fun _ : ι ↦ Fin q) T)
        (RegionConfig (fun _ : ι ↦ Fin q) T) r :=
  (system_eq_of_owner_iff S (S.changeOwner_owner_eq_iff_of_ne hTP hrQ hrP)).trans
    (addPair_of_ne hQP _ _ hrQ hrP).symm

local notation "A" => RegionConfig (fun _ : ι ↦ Fin q) T
set_option quotPrecheck false in
local notation "U" => ComplConfig (fun _ : ι ↦ Fin q) (T ∪ E)
local notation "VEnv" => ({x // x ∈ E ∧ S.owner x = P₀} → Fin q)
local notation "S'" => S.changeOwner T Q

variable (hTE : Disjoint T E) (hTP : ∀ x ∈ T, S.owner x = P₀)
  (hU : ∀ x ∉ T ∪ E, S.owner x = P₀) (hQP : Q ≠ P₀)

local notation "Z" => addPair (S.system q) hQP A A

/-- The basis of `P∘` with a fresh pair, read on the environment, the two copies of the born
region and the rest. -/
def birthInputEquiv :
    Z P₀ ≃ VEnv × (A × (A × U)) :=
  (addPairRight hQP A A).trans
    ((Equiv.refl A).prodCongr (birthEquivP hTE hTP hU)) |>.trans
    ((Equiv.prodAssoc A VEnv (A × U)).symm.trans (teuShuffle A VEnv (A × U)))

/-- **The local operations of a birth after the pair source**: at `Q∘` the new copy of `T`
joins its sites; at `P∘` the contraction `Vᴴ (1_{B_T} ⊗ K)`, with the sites of `E` that `P∘` owns
left untouched; the identity elsewhere. -/
noncomputable def birthFamily
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) (r : P) :
    Matrix ((S').system q r) (Z r) ℂ :=
  if hrQ : r = Q then
    cast (congrArg (fun s ↦ Matrix ((S').system q s) (Z s) ℂ) hrQ.symm)
      ((birthEquivQ hTP hQP).trans (addPairLeft hQP A A).symm).toPEquiv.toMatrix
  else if hrP : r = P₀ then
    cast (congrArg (fun s ↦ Matrix ((S').system q s) (Z s) ℂ) hrP.symm)
      (reindex (birthEquivP' hTE hQP hU).symm
        (birthInputEquiv hTE hTP hU hQP).symm
        ((1 : Matrix VEnv VEnv ℂ) ⊗ₖ birthPartyMatrix σ.V σ.s))
  else (Equiv.cast (birth_system_eq hTP hQP hrQ hrP)).toPEquiv.toMatrix

/-- **The birth as a word** (Lemma 6.5, `Q∘ ≠ P∘`): the normalized pair source `s` on a fresh
copy of `T` at `Q∘` and a fresh `B_T` at `P∘`, then the local operations `birthFamily`.
Source: proof of Lemma 6.5, `05-frames.tex`, lines 414–420. -/
noncomputable def birthWord
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    Word (S.system q) ((S').system q) :=
  (Word.sourceAt hQP A A (WithLp.toLp 2 σ.s) (S.system q)).comp
    (PartyCircuit.localOps (birthFamily hTE hTP hU hQP σ))

/-- The birth word is allowed: the pair source is normalized and the local operations are
contractions. -/
theorem isAllowed_birthWord
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (birthWord hTE hTP hU hQP σ).IsAllowed := by
  refine Word.IsAllowed.comp (Word.isAllowed_sourceAt hQP _ _
    (EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct σ.star_s) _) fun r ↦ ?_
  by_cases hrQ : r = Q
  · subst r
    rw [birthFamily, dite_eq_left rfl, cast_eq]
    exact l2_opNorm_toMatrix_toPEquiv_le _
  by_cases hrP : r = P₀
  · subst r
    rw [birthFamily, dite_eq_right hrQ, dite_eq_left rfl, cast_eq]
    let : DecidableEq (VEnv × (A × (A × U))) := instDecidableEqProd
    exact (l2_opNorm_reindex _ _ _).le.trans ((l2_opNorm_one_kronecker_le _).trans
      (norm_birthPartyMatrix_le_one σ.isIsometry σ.star_s))
  rw [birthFamily, dite_eq_right hrQ, dite_eq_right hrP]
  exact l2_opNorm_toMatrix_toPEquiv_le _

/-- The birth word uses only `P∘` and `Q∘`. -/
theorem usesOnly_birthWord
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (birthWord hTE hTP hU hQP σ).UsesOnly {P₀, Q} := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr ⊢
    tauto
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
    refine ⟨birth_system_eq hTP hQP hr.2 hr.1, fun y x ↦ ?_⟩
    rw [birthFamily, dite_eq_right hr.2, dite_eq_right hr.1]
    simp [PEquiv.toMatrix_apply]

/-- The birth word has one pair source. -/
theorem sourceCount_birthWord
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (birthWord hTE hTP hU hQP σ).sourceCount = 1 :=
  rfl

/-- **The birth word in canonical coordinates** is the canonical map `𝐁` of the splitting
data. Source: `05-frames.tex`, lines 420–426. -/
theorem op_birthWord [Fintype P]
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (birthWord hTE hTP hU hQP σ).op =
      reindex (blockConfigEquiv (S').owner (fun _ ↦ Fin q)).symm
        (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (configBirthOp Finset.subset_union_left σ) := by
  ext y x
  rw [birthWord, Word.op_comp, show
    Word.op (PartyCircuit.localOps (birthFamily hTE hTP hU hQP σ)) =
      piKronecker (birthFamily hTE hTP hU hQP σ) from PartyCircuit.op_localOps _ _,
    Word.op_sourceAt, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.symm_symm,
    Matrix.mul_apply, ← (addPairConfigEquiv hQP A A).symm.sum_comp, Fintype.sum_prod_type]
  simp only [prepMatrix_apply, Equiv.apply_symm_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, piKronecker_apply]
  rw [configBirthOp_apply_changeOwner hTE hTP hU hQP σ y x]
  let c' := blockConfigEquiv (S').owner (fun _ ↦ Fin q) y
  let c := blockConfigEquiv S.owner (fun _ ↦ Fin q) x
  let e := addPairConfigEquiv (X := S.system q) hQP A A
  let u' := birthEquivP' hTE hQP hU (y P₀)
  let u := birthEquivP hTE hTP hU (x P₀)
  let z := birthEquivQ hTP hQP (y Q)
  let f := birthFamily hTE hTP hU hQP σ
  have hQ (ab : A × A) :
      f Q (y Q) (e.symm (ab, x) Q) = if z = (ab.1, x Q) then 1 else 0 := by
    dsimp only [f, e]
    rw [birthFamily, dite_eq_left rfl, cast_eq, addPairConfigEquiv_symm_apply_left]
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Equiv.trans_apply, ← Equiv.eq_symm_apply, Equiv.symm_symm, Equiv.apply_symm_apply, z]
  have hP (ab : A × A) :
      f P₀ (y P₀) (e.symm (ab, x) P₀) =
        (if u'.1 = u.1 then 1 else 0) * birthPartyMatrix σ.V σ.s u'.2 (ab.2, u.2) := by
    dsimp only [f, e]
    rw [birthFamily, dite_eq_right (Ne.symm hQP), dite_eq_left rfl, cast_eq,
      addPairConfigEquiv_symm_apply_right]
    simp [reindex_apply, submatrix_apply, kroneckerMap_apply, birthInputEquiv,
      u, u', Matrix.one_apply, teuShuffle]
  have hR (ab : A × A) (r : P) (hr : r ∈ (Finset.univ.erase Q).erase P₀) :
      f r (y r) (e.symm (ab, x) r) =
        if ∀ v, S.owner v = r → c' v = c v then 1 else 0 := by
    have hrP : r ≠ P₀ := (Finset.mem_erase.mp hr).1
    have hrQ : r ≠ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    dsimp only [f, e]
    rw [birthFamily, dite_eq_right hrQ, dite_eq_right hrP,
      addPairConfigEquiv_symm_apply_of_ne _ _ _ _ hrQ hrP]
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Equiv.cast_apply]
    have e₁ := system_eq_of_owner_iff (q := q) S (S.changeOwner_owner_eq_iff_of_ne hTP hrQ hrP)
    have hcast (h₁ : (S').system q r = Z r) (h₂ : S.system q r = Z r) :
        cast h₁ (y r) = cast h₂ (x r) ↔ cast e₁ (y r) = x r := by
      rw [show cast h₁ (y r) = cast h₂ (cast e₁ (y r)) from (cast_cast e₁ h₂ (y r)).symm,
        cast_inj]
    exact if_congr ((hcast _ _).trans (cast_changeOwner_system_iff hTP hrQ hrP y x e₁))
      rfl rfl
  let D := ∀ r ∈ (Finset.univ.erase Q).erase P₀, ∀ v, S.owner v = r → c' v = c v
  have hprod (ab : A × A) :
      (∏ k, f k (y k) (e.symm (ab, x) k)) =
        (if z = (ab.1, x Q) then 1 else 0) *
          ((if u'.1 = u.1 then 1 else 0) * birthPartyMatrix σ.V σ.s u'.2 (ab.2, u.2) *
            (if D then 1 else 0)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Q),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hQP, Finset.mem_univ P₀⟩),
      hQ, hP, Finset.prod_congr rfl (hR ab), Finset.prod_boole]
    congr 2
    split_ifs <;> rfl
  have hδ : (∀ v ∈ E, c' v = c v) ↔ z.2 = x Q ∧ u'.1 = u.1 ∧ D :=
    forall_mem_environment_iff hTE hTP hU hQP y x
  change (∑ ab : A × A, (∏ k, f k (y k) (e.symm (ab, x) k)) * σ.s ab) =
    (if ∀ v ∈ E, c' v = c v then 1 else 0) *
      ((birthKernel σ.V σ.s)ᴴ * birthKernel σ.V σ.s) (z.1, u'.2) u.2
  simp only [hprod]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single z.1 fun t ht ↦
    Finset.sum_eq_zero fun b _ ↦ by rw [ite_eq_right fun h ↦ ht (congrArg Prod.fst h).symm]; ring]
  have hc : z = (z.1, x Q) ↔ z.2 = x Q := by simp [Prod.ext_iff]
  rw [if_congr hδ rfl rfl, ← sum_birthPartyMatrix_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [if_congr hc rfl rfl, ite_and, ite_and]
  by_cases ha : z.2 = x Q <;> by_cases hb : u'.1 = u.1 <;> by_cases hd : D <;>
    simp only [ha, hb, hd, ↓reduceIte] <;> ring

/-! ### The death -/

local notation "effect" σ =>
  PairEffectGate.ofAddPair hQP A A (WithLp.toLp 2 (SplittingData.s σ)) (S.system q)

/-- **The death as a circuit of local operations and one pair effect** (Lemma 6.5,
`Q∘ ≠ P∘`): from the sheet in which `T` is owned by `Q∘` to the sheet in which it is owned by
`P∘`, the adjoints of the local operations of the birth, then the normalized pair effect `⟨s|` on
the copy of `T` at `Q∘` and on `B_T` at `P∘`. The contraction `Kᴴ` acts on other factors than the
pair effect, so it is applied before it. Source: proof of Lemma 6.5, `05-frames.tex`,
lines 439–444. -/
noncomputable def deathChain
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    PartyCircuit (ChainGate (P := P)) ((S').system q) (S.system q) :=
  PartyCircuit.comp
    (PartyCircuit.localOps (fun r ↦ (birthFamily hTE hTP hU hQP σ r)ᴴ))
    (PartyCircuit.gate {Q, P₀} (effect σ).outside (.inr (effect σ)))

/-- **The death chain in canonical coordinates** is the canonical map `𝐁` of the splitting
data: it is the adjoint of the birth, and `𝐁` is Hermitian. Source: `05-frames.tex`,
lines 442–443. -/
theorem op_deathChain [Fintype P]
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (deathChain hTE hTP hU hQP σ).op chainEv =
      reindex (blockConfigEquiv S.owner (fun _ ↦ Fin q)).symm
        (blockConfigEquiv (S').owner (fun _ ↦ Fin q)).symm
        (configBirthOp Finset.subset_union_left σ) := by
  have he : (PartyCircuit.gate {Q, P₀} (effect σ).outside
      (.inr (effect σ) : ChainGate _ _ _)).op chainEv =
        (Word.sourceAt hQP A A (WithLp.toLp 2 σ.s) (S.system q)).opᴴ := by
    have hconfig : (effect σ).configEquiv = addPairConfigEquiv hQP A A :=
      SourceGate.configEquiv_ofAddPair hQP A A (WithLp.toLp 2 σ.s) (S.system q)
    rw [ChainGate.op_gate_inr, Word.op_sourceAt, conjTranspose_prepMatrix, hconfig]
    rfl
  have h : (deathChain hTE hTP hU hQP σ).op chainEv =
      (birthWord hTE hTP hU hQP σ).opᴴ := by
    rw [deathChain, PartyCircuit.op_comp (P := P) (G := ChainGate), he,
      PartyCircuit.op_localOps, birthWord, Word.op_comp,
      show (Word.op (PartyCircuit.localOps (birthFamily hTE hTP hU hQP σ))) =
        piKronecker (birthFamily hTE hTP hU hQP σ) from PartyCircuit.op_localOps _ _,
      conjTranspose_mul, conjTranspose_piKronecker]
  rw [h, op_birthWord, conjTranspose_reindex,
    (configBirthOp_isHermitian Finset.subset_union_left σ).eq]

/-- The death chain is allowed: the pair effect is normalized and the local operations are
contractions. -/
theorem isAllowed_deathChain
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (deathChain hTE hTP hU hQP σ).IsAllowed chainEv ChainGate.IsAllowed := by
  have hη := EuclideanSpace.norm_toLp_eq_one_of_star_dotProduct σ.star_s
  refine ⟨fun r ↦ ?_, (PairEffectGate.norm_ev_le _ ()).trans hη.le, hη⟩
  change ‖(birthFamily hTE hTP hU hQP σ r)ᴴ‖ ≤ 1
  rw [l2_opNorm_conjTranspose]
  exact (isAllowed_birthWord hTE hTP hU hQP σ).2 r

/-- The death chain uses only `P∘` and `Q∘`. -/
theorem usesOnly_deathChain
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (deathChain hTE hTP hU hQP σ).UsesOnly {P₀, Q} := by
  have h := usesOnly_birthWord hTE hTP hU hQP σ
  refine ⟨fun r hr ↦ ?_, h.1⟩
  obtain ⟨e, he⟩ := h.2 r hr
  refine ⟨e.symm, fun y x ↦ ?_⟩
  change (birthFamily hTE hTP hU hQP σ r)ᴴ y x = _
  rw [conjTranspose_apply, he]
  have hx : cast e x = y ↔ cast e.symm y = x := by
    constructor
    · intro h
      rw [← h, cast_cast, cast_eq]
    · intro h
      rw [← h, cast_cast, cast_eq]
  split_ifs <;> simp_all

/-- The death chain has one gate. -/
theorem numGates_deathChain
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (deathChain hTE hTP hU hQP σ).numGates = 1 :=
  rfl

/-- The only gate of the death chain is a pair effect. -/
theorem forallGate_isRight_deathChain
    (σ : SplittingData (fun _ : ι ↦ Fin q) T (T ∪ E)) :
    (deathChain hTE hTP hU hQP σ).ForallGate fun _ _ _ g ↦ Sum.isRight g :=
  ⟨trivial, rfl⟩

end Birth

end Sheet

end QuantumCircuit.Party
