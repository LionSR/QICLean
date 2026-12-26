/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import QICLean.ManyBody.Sites.Support
public import QICLean.ManyBody.Sites.LocalNet
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Analysis.Exponential.CommutingTransport

/-!
# On-site charges with integer eigenvalues

A family `q` of Hermitian operators `q v`, each supported on its site `v` and with integer
eigenvalues, and the charge `Q_D = ∑_{v ∈ D} q v` of a region `D`.

## Main definitions

* `ManyBody.IsLocalCharge` — local charges with integer eigenvalues in a net of local algebras.
* `ManyBody.IsOnSiteCharge` — on-site charges with integer eigenvalues of a spin system.
* `ManyBody.regionCharge` — the charge of a region.

## Main results

* `ManyBody.IsOnSiteCharge.hermitianUnitaryPath_two_pi` — `e^{2πi Q_D} = 1`.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: index theorem`, eq.
  `A:IntegerCharge`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*}

/-- The charge `Q_D = ∑_{v ∈ D} q v` of a region. Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, Section `sec: index theorem`. -/
def regionCharge {n : Type*} (q : V → Matrix n n ℂ) (D : Finset V) : Matrix n n ℂ :=
  ∑ v ∈ D, q v

theorem regionCharge_union [DecidableEq V] {n : Type*} (q : V → Matrix n n ℂ) {D D' : Finset V}
    (h : Disjoint D D') : regionCharge q (D ∪ D') = regionCharge q D + regionCharge q D' :=
  Finset.sum_union h

/-- The charge of `Γ` is the sum of the charges of its parts in `S₁`, in `S₂` and outside both. -/
theorem regionCharge_eq_add [DecidableEq V] {n : Type*} (q : V → Matrix n n ℂ) (Γ : Finset V)
    {S₁ S₂ : Finset V} (hS : Disjoint S₁ S₂) : regionCharge q Γ = regionCharge q (Γ ∩ S₁) +
      regionCharge q (Γ \ (S₁ ∪ S₂)) + regionCharge q (Γ ∩ S₂) := by
  rw [← regionCharge_union _ (Finset.disjoint_left.mpr fun v hv hv' ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv hv'
    exact hv'.2 (Or.inl hv.2)), ← regionCharge_union _ (Finset.disjoint_left.mpr fun v hv hv' ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv hv'
    rcases hv with hv | hv
    · exact Finset.disjoint_left.mp hS hv.2 hv'.2
    · exact hv.2 (Or.inr hv'.2))]
  congr 1
  ext v
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  tauto

section LocalNet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The charge `Q_D = ∑_{Z ⊆ D} q_Z` of a region, for charges `q_Z` indexed by the regions.
Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, eq. `local charge`. -/
def totalCharge (q : Finset V → Matrix n n ℂ) (D : Finset V) : Matrix n n ℂ :=
  ∑ Z ∈ D.powerset, q Z

/-- **Local charges with integer eigenvalues** in a net of local algebras `region`: the charge
`q_Z` of a region `Z` lies in the algebra of `Z`, is Hermitian and has integer eigenvalues, and
any two of them commute. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section
`sec:charge`; the condition `q_Z = 0` unless the diameter of `Z` is at most a constant is a
hypothesis of the theorems which use it. The on-site charges of arXiv:1810.07351, eq.
`A:IntegerCharge`, are the case `ManyBody.onSiteCharge`. -/
structure IsLocalCharge (region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ))
    (q : Finset V → Matrix n n ℂ) : Prop where
  /-- The charge of a region lies in the algebra of the region. -/
  mem (Z : Finset V) : q Z ∈ region Z
  /-- The charge of a region is Hermitian. -/
  isHermitian (Z : Finset V) : (q Z).IsHermitian
  /-- The eigenvalues of the charge of a region are integers. -/
  spectrum_subset (Z : Finset V) : spectrum ℂ (q Z) ⊆ Set.range ((↑) : ℤ → ℂ)
  /-- The charges of two regions commute. -/
  commute (Z Z' : Finset V) : Commute (q Z) (q Z')

namespace IsLocalCharge

variable {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {q : Finset V → Matrix n n ℂ}

/-- A sum of charges of regions inside `D` lies in the algebra of `D`. -/
theorem sum_mem (hR : IsLocalNet region) (hq : IsLocalCharge region q) {s : Finset (Finset V)}
    {D : Finset V} (hs : ∀ Z ∈ s, Z ⊆ D) : ∑ Z ∈ s, q Z ∈ region D :=
  _root_.sum_mem fun Z hZ ↦ hR.mono (hs Z hZ) (hq.mem Z)

/-- The charge of a region lies in the algebra of the region. -/
theorem totalCharge_mem (hR : IsLocalNet region) (hq : IsLocalCharge region q) (D : Finset V) :
    totalCharge q D ∈ region D :=
  hq.sum_mem hR fun _ hZ ↦ Finset.mem_powerset.mp hZ

theorem isHermitian_sum (hq : IsLocalCharge region q) (s : Finset (Finset V)) :
    (∑ Z ∈ s, q Z).IsHermitian :=
  isSelfAdjoint_sum _ fun Z _ ↦ hq.isHermitian Z

theorem isHermitian_totalCharge (hq : IsLocalCharge region q) (D : Finset V) :
    (totalCharge q D).IsHermitian :=
  hq.isHermitian_sum _

/-- Two sums of charges commute. -/
theorem commute_sum (hq : IsLocalCharge region q) (s s' : Finset (Finset V)) :
    Commute (∑ Z ∈ s, q Z) (∑ Z ∈ s', q Z) :=
  Commute.sum_left _ _ _ fun Z _ ↦ Commute.sum_right _ _ _ fun Z' _ ↦ hq.commute Z Z'

/-- The charges of two regions commute. -/
theorem commute_totalCharge (hq : IsLocalCharge region q) (D D' : Finset V) :
    Commute (totalCharge q D) (totalCharge q D') :=
  hq.commute_sum _ _

/-- **A sum of charges has integer eigenvalues**, in the form `e^{2πi Q} = 1`. -/
theorem hermitianUnitaryPath_sum_two_pi (hq : IsLocalCharge region q) (s : Finset (Finset V)) :
    hermitianUnitaryPath (∑ Z ∈ s, q Z) (2 * Real.pi) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianUnitaryPath]
  | insert Z s hZ ih =>
    rw [Finset.sum_insert hZ, hermitianUnitaryPath_add_of_commute _ _
      (Commute.sum_right _ _ _ fun Z' _ ↦ hq.commute Z Z'),
      hermitianUnitaryPath_two_pi_eq_one (hq.isHermitian Z) (hq.spectrum_subset Z), one_mul]
    exact ih

/-- **The charge of a region has integer eigenvalues**, in the form `e^{2πi Q_D} = 1`. -/
theorem hermitianUnitaryPath_two_pi (hq : IsLocalCharge region q) (D : Finset V) :
    hermitianUnitaryPath (totalCharge q D) (2 * Real.pi) = 1 :=
  hq.hermitianUnitaryPath_sum_two_pi _

/-- **The splitting of the charge at two regions.** Let every charge `q_Z` of a region `Z ⊆ Γ`
which meets `S_j` lie inside `S_j'`.
Then `Q_Γ = Q₁ + Q_m + Q₂` with `Q_j` in the algebra of `S_j'` and `Q_m`, the sum of the charges
of the regions meeting neither `S₁` nor `S₂`, commuting with the algebras of `S₁` and `S₂` and with
`Q₁` and `Q₂`. All three are Hermitian with integer eigenvalues. Bachmann, Bols, De Roeck and
Fraas, arXiv:2001.06458, Section `sec: proof index`, eq. `commutations pm`: the parts `Q_±`
"reduce to the charge away from `∂_±`". -/
private theorem exists_split_aux (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    {Γ S₁ S₂ S₁' S₂' : Finset V} (h₁ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₁ → Z ⊆ S₁')
    (h₂ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₂ → Z ⊆ S₂') :
    ∃ Q₁ Qm Q₂ : Matrix n n ℂ, totalCharge q Γ = Q₁ + Qm + Q₂ ∧ Q₁ ∈ region S₁' ∧
      Q₂ ∈ region S₂' ∧ (∀ A ∈ region S₁, Commute A Qm) ∧ (∀ B ∈ region S₂, Commute Qm B) ∧
      Commute Q₁ Qm ∧ Commute Qm Q₂ ∧ Q₁.IsHermitian ∧ Qm.IsHermitian ∧ Q₂.IsHermitian ∧
      hermitianUnitaryPath Q₁ (2 * Real.pi) = 1 ∧ hermitianUnitaryPath Qm (2 * Real.pi) = 1 ∧
      hermitianUnitaryPath Q₂ (2 * Real.pi) = 1 := by
  classical
  set s₁ := Γ.powerset.filter fun Z ↦ ¬Disjoint Z S₁
  set sm := Γ.powerset.filter fun Z ↦ Disjoint Z S₁ ∧ Disjoint Z S₂
  set s₂ := Γ.powerset.filter fun Z ↦ Disjoint Z S₁ ∧ ¬Disjoint Z S₂
  have hmem {s : Finset (Finset V)} {D : Finset V}
      (hs : ∀ Z ∈ s, q Z ≠ 0 → Z ⊆ D) : ∑ Z ∈ s, q Z ∈ region D :=
    _root_.sum_mem fun Z hZ ↦ by
      by_cases h : q Z = 0
      · exact h ▸ zero_mem _
      · exact hR.mono (hs Z hZ h) (hq.mem Z)
  have hsub {Z : Finset V} {p : Finset V → Prop} [DecidablePred p]
      (hZ : Z ∈ Γ.powerset.filter p) : Z ⊆ Γ ∧ p Z := by
    simpa only [Finset.mem_filter, Finset.mem_powerset] using hZ
  have hm : ∑ Z ∈ sm, q Z ∈ region (Γ \ (S₁ ∪ S₂)) := hmem fun Z hZ _ ↦ by
    obtain ⟨hZΓ, hZ₁, hZ₂⟩ := hsub hZ
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hZΓ hv, by
      rw [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hZ₁ hv, Finset.disjoint_left.mp hZ₂ hv⟩⟩
  have hd₁ : Disjoint S₁ (Γ \ (S₁ ∪ S₂)) := Finset.disjoint_left.mpr fun v hv hv' ↦
    (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_left _ hv)
  have hd₂ : Disjoint (Γ \ (S₁ ∪ S₂)) S₂ := Finset.disjoint_left.mpr fun v hv' hv ↦
    (Finset.mem_sdiff.mp hv').2 (Finset.mem_union_right _ hv)
  refine ⟨∑ Z ∈ s₁, q Z, ∑ Z ∈ sm, q Z, ∑ Z ∈ s₂, q Z, ?_, hmem fun Z hZ h ↦ ?_,
    hmem fun Z hZ h ↦ ?_, fun A hA ↦ hR.commute_of_disjoint hd₁ hA hm,
    fun B hB ↦ hR.commute_of_disjoint hd₂ hm hB, hq.commute_sum _ _, hq.commute_sum _ _,
    hq.isHermitian_sum _, hq.isHermitian_sum _, hq.isHermitian_sum _,
    hq.hermitianUnitaryPath_sum_two_pi _, hq.hermitianUnitaryPath_sum_two_pi _,
    hq.hermitianUnitaryPath_sum_two_pi _⟩
  · rw [totalCharge, ← Finset.sum_filter_add_sum_filter_not Γ.powerset fun Z ↦ ¬Disjoint Z S₁,
      ← Finset.sum_filter_add_sum_filter_not (Γ.powerset.filter fun Z ↦ ¬¬Disjoint Z S₁)
        fun Z ↦ Disjoint Z S₂, Finset.filter_filter, Finset.filter_filter]
    simp only [not_not, s₁, sm, s₂]
    abel
  · exact h₁ Z (hsub hZ).1 h (hsub hZ).2
  · exact h₂ Z (hsub hZ).1 h (hsub hZ).2.2

/-- **Two commuting algebras for the transport of charges of finite range.** Let `S₁ ⊆ S₁'` and
`S₂ ⊆ S₂'` with `S₁'` and `S₂'` disjoint, and let every charge `q_Z` of a region `Z ⊆ Γ` which meets
`S_j` lie inside `S_j'`. There are commuting `*`-algebras `𝓐` and `𝓑` with
`𝓡(S₁) ≤ 𝓐 ≤ 𝓡(S₁')` and `𝓡(S₂) ≤ 𝓑 ≤ 𝓡(S₂')` and a splitting `Q_Γ = Q₁ + Q_m + Q₂`, with `Q₁` in
`𝓐`, `Q₂` in `𝓑` and `Q_m` commuting with both, all Hermitian with integer eigenvalues: the input
of `exists_int_norm_inner_transport_sub_le` and `exists_int_norm_trace_transport_sub_le`. The
algebra `𝓐` consists of the elements of `𝓡(S₁')` commuting with `Q_m`. Bachmann, Bols, De Roeck
and Fraas, arXiv:2001.06458, Section `sec: proof index`, eq. `commutations pm`. -/
theorem exists_split (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    {Γ S₁ S₂ S₁' S₂' : Finset V} (hS : Disjoint S₁' S₂') (hS₁ : S₁ ⊆ S₁') (hS₂ : S₂ ⊆ S₂')
    (h₁ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₁ → Z ⊆ S₁')
    (h₂ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₂ → Z ⊆ S₂') :
    ∃ (𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)) (Q₁ Qm Q₂ : Matrix n n ℂ),
      region S₁ ≤ 𝓐 ∧ 𝓐 ≤ region S₁' ∧ region S₂ ≤ 𝓑 ∧ 𝓑 ≤ region S₂' ∧
      (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) ∧ totalCharge q Γ = Q₁ + Qm + Q₂ ∧ Q₁ ∈ 𝓐 ∧ Q₂ ∈ 𝓑 ∧
      (∀ A ∈ 𝓐, Commute A Qm) ∧ (∀ B ∈ 𝓑, Commute Qm B) ∧
      Q₁.IsHermitian ∧ Qm.IsHermitian ∧ Q₂.IsHermitian ∧
      hermitianUnitaryPath Q₁ (2 * Real.pi) = 1 ∧ hermitianUnitaryPath Qm (2 * Real.pi) = 1 ∧
      hermitianUnitaryPath Q₂ (2 * Real.pi) = 1 := by
  obtain ⟨Q₁, Qm, Q₂, hQ, hQ₁, hQ₂, hm₁, hm₂, hc₁, hc₂, hQ₁H, hQmH, hQ₂H, hQ₁i, hQmi, hQ₂i⟩ :=
    hq.exists_split_aux hR h₁ h₂
  have hcen {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ region S) (hAm : Commute A Qm) :
      A ∈ region S ⊓ StarSubalgebra.centralizer ℂ {Qm} :=
    StarSubalgebra.mem_inf.mpr ⟨hA, (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
      fun g hg ↦ by
        rw [Set.mem_singleton_iff.mp hg, show star Qm = Qm from hQmH.eq]
        exact ⟨hAm.eq.symm, hAm.eq.symm⟩⟩
  have hcom {S : Finset V} {A : Matrix n n ℂ}
      (hA : A ∈ region S ⊓ StarSubalgebra.centralizer ℂ {Qm}) : Commute A Qm :=
    ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp (StarSubalgebra.mem_inf.mp hA).2 Qm
      rfl).1.symm
  exact ⟨_, _, Q₁, Qm, Q₂, fun A hA ↦ hcen (hR.mono hS₁ hA) (hm₁ A hA), inf_le_left,
    fun B hB ↦ hcen (hR.mono hS₂ hB) (hm₂ B hB).symm, inf_le_left,
    fun A hA B hB ↦ hR.commute_of_disjoint hS (StarSubalgebra.mem_inf.mp hA).1
      (StarSubalgebra.mem_inf.mp hB).1, hQ, hcen hQ₁ hc₁, hcen hQ₂ hc₂.symm, fun A hA ↦ hcom hA,
    fun B hB ↦ (hcom hB).symm, hQ₁H, hQmH, hQ₂H, hQ₁i, hQmi, hQ₂i⟩

end IsLocalCharge

variable [DecidableEq V]

/-- The charges of regions given by charges `q v` of the sites: `q v` for the region `{v}` and `0`
for the other regions. -/
def onSiteCharge (q : V → Matrix n n ℂ) (Z : Finset V) : Matrix n n ℂ :=
  ∑ v ∈ Z, if {v} = Z then q v else 0

omit [Fintype n] [DecidableEq n] in
theorem onSiteCharge_singleton (q : V → Matrix n n ℂ) (v : V) : onSiteCharge q {v} = q v := by
  simp [onSiteCharge]

omit [Fintype n] [DecidableEq n] in
theorem onSiteCharge_eq_zero (q : V → Matrix n n ℂ) {Z : Finset V} (hZ : ∀ v, Z ≠ {v}) :
    onSiteCharge q Z = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm (hZ v)]

omit [Fintype n] [DecidableEq n] in
/-- Every region is a site or carries the charge `0`. -/
theorem onSiteCharge_cases (q : V → Matrix n n ℂ) (Z : Finset V) :
    (∃ v, Z = {v} ∧ onSiteCharge q Z = q v) ∨ onSiteCharge q Z = 0 := by
  by_cases h : ∃ v, Z = {v}
  · obtain ⟨v, rfl⟩ := h
    exact Or.inl ⟨v, rfl, onSiteCharge_singleton q v⟩
  · exact Or.inr (onSiteCharge_eq_zero q fun v hv ↦ h ⟨v, hv⟩)

omit [Fintype n] [DecidableEq n] in
/-- A region with a nonzero on-site charge which meets `S` lies in `S`: on-site charges have range
`0`. -/
theorem subset_of_onSiteCharge_ne_zero (q : V → Matrix n n ℂ) {Z S : Finset V}
    (hZ : onSiteCharge q Z ≠ 0)
    (hZS : ¬Disjoint Z S) : Z ⊆ S := by
  rcases onSiteCharge_cases q Z with ⟨v, rfl, -⟩ | h
  · rwa [Finset.singleton_subset_iff, ← not_not (a := v ∈ S), ← Finset.disjoint_singleton_left]
  · exact absurd h hZ

omit [Fintype n] [DecidableEq n] in
theorem totalCharge_onSiteCharge (q : V → Matrix n n ℂ) (D : Finset V) :
    totalCharge (onSiteCharge q) D = regionCharge q D := by
  rw [totalCharge, regionCharge,
    ← Finset.sum_subset (s₁ := D.map ⟨({·}), Finset.singleton_injective⟩)
    (fun Z hZ ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hZ
      simpa using hv)
    (fun Z hZD hZ ↦ onSiteCharge_eq_zero q fun v hv ↦ hZ (by
      subst hv
      exact Finset.mem_map_of_mem _
        (Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hZD)))), Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ onSiteCharge_singleton q v

/-- **On-site charges are local charges**: charges `q v` in the algebras of the sites, Hermitian
and with integer eigenvalues. -/
theorem isLocalCharge_onSiteCharge {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
    (hR : IsLocalNet region) {q : V → Matrix n n ℂ} (hmem : ∀ v, q v ∈ region {v})
    (hH : ∀ v, (q v).IsHermitian) (hspec : ∀ v, spectrum ℂ (q v) ⊆ Set.range ((↑) : ℤ → ℂ)) :
    IsLocalCharge region (onSiteCharge q) where
  mem Z := by
    rcases onSiteCharge_cases q Z with ⟨v, rfl, h⟩ | h
    · exact h ▸ hmem v
    · exact h ▸ zero_mem _
  isHermitian Z := by
    rcases onSiteCharge_cases q Z with ⟨v, -, h⟩ | h
    · exact h ▸ hH v
    · exact h ▸ isHermitian_zero
  spectrum_subset Z := by
    rcases onSiteCharge_cases q Z with ⟨v, -, h⟩ | h
    · exact h ▸ hspec v
    · rw [h]
      intro x hx
      rw [spectrum.mem_iff, sub_zero] at hx
      refine ⟨0, by_contra fun h0 ↦ hx ((IsUnit.mk0 x fun e ↦ h0 (by simp [e])).map _)⟩
  commute Z Z' := by
    classical
    have key (v w : V) : Commute (q v) (q w) := by
      rcases eq_or_ne v w with rfl | h
      · exact Commute.refl _
      · exact hR.commute_of_disjoint (Finset.disjoint_singleton.mpr h) (hmem v) (hmem w)
    rcases onSiteCharge_cases q Z with ⟨v, -, h⟩ | h <;>
      rcases onSiteCharge_cases q Z' with ⟨w, -, h'⟩ | h' <;> rw [h, h']
    · exact key v w
    · exact Commute.zero_right _
    · exact Commute.zero_left _

/-! ### Charges of finite range -/

omit [Fintype n] [DecidableEq n] in
/-- The terms of a charge have range `R` in a graph `G`: every nonzero term `q Z` sits on a set of
diameter at most `R` in the graph distance. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458,
Section `sec:charge` (lines 260–286): `diam(Z) ≤ R_Q` for every `q_Z`. -/
def HasChargeRange (G : SimpleGraph V) (q : Finset V → Matrix n n ℂ) (R : ℕ) : Prop :=
  ∀ Z, q Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, G.edist x y ≤ R

omit [Fintype n] [DecidableEq n] in
/-- A term of range `R` that meets a region lies in the `R`-neighbourhood of the region. -/
theorem HasChargeRange.subset_graphNeighborhood [Fintype V] {G : SimpleGraph V}
    {q : Finset V → Matrix n n ℂ} {R : ℕ} (h : HasChargeRange G q R) {Z S : Finset V}
    (hZ : q Z ≠ 0) (hZS : ¬Disjoint Z S) :
    Z ⊆ graphNeighborhood G S R := by
  obtain ⟨x, hxZ, hxS⟩ := Finset.not_disjoint_iff.mp hZS
  exact fun y hy ↦ mem_graphNeighborhood.mpr ⟨x, hxS, h Z hZ x hxZ y hy⟩

omit [Fintype n] [DecidableEq n] [DecidableEq V] in
/-- A term of range `R` lies in the ball of radius `R` about each of its sites. -/
theorem HasChargeRange.subset_graphBall [Fintype V] {G : SimpleGraph V}
    {q : Finset V → Matrix n n ℂ} {R : ℕ} (h : HasChargeRange G q R) {Z : Finset V}
    (hZ : q Z ≠ 0) {x : V} (hx : x ∈ Z) : Z ⊆ graphBall G x R :=
  fun y hy ↦ mem_graphBall.mpr (h Z hZ x hx y hy)

omit [Fintype n] [DecidableEq n] [DecidableEq V] in
/-- If the balls of radius `R` have at most `K` sites, so do the supports of the nonzero terms of
a charge of range `R`. -/
theorem HasChargeRange.card_le [Fintype V] {G : SimpleGraph V} {q : Finset V → Matrix n n ℂ}
    {R K : ℕ} (h : HasChargeRange G q R) (hK : ∀ x, (graphBall G x R).card ≤ K) {Z : Finset V}
    (hZ : q Z ≠ 0) : Z.card ≤ K := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Nat.zero_le K
  · exact (Finset.card_le_card (h.subset_graphBall hZ hx)).trans (hK x)

omit [DecidableEq n] [DecidableEq V] in
/-- If the balls of radius `R` have at most `K` sites, a charge of range `R` has at most
`1 + |V| 2^K` nonzero terms. -/
theorem HasChargeRange.card_filter_ne_zero_le [Fintype V] {G : SimpleGraph V}
    {q : Finset V → Matrix n n ℂ} {R K : ℕ} (h : HasChargeRange G q R)
    (hK : ∀ x, (graphBall G x R).card ≤ K) (Γ : Finset V) :
    (Γ.powerset.filter fun Z ↦ q Z ≠ 0).card ≤ 1 + Fintype.card V * 2 ^ K := by
  classical
  calc _ ≤ (insert ∅ (Finset.univ.biUnion fun x ↦ (graphBall G x R).powerset)).card := by
        refine Finset.card_le_card fun Z hZ ↦ ?_
        rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
            Finset.mem_powerset.mpr (h.subset_graphBall (Finset.mem_filter.mp hZ).2 hx)⟩)
    _ ≤ 1 + ∑ x, (graphBall G x R).powerset.card := by
        rw [add_comm]
        exact (Finset.card_insert_le _ _).trans (by gcongr; exact Finset.card_biUnion_le)
    _ ≤ 1 + Fintype.card V * 2 ^ K := by
        gcongr
        rw [← smul_eq_mul, ← Finset.card_univ]
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ by
          rw [Finset.card_powerset]
          exact Nat.pow_le_pow_right two_pos (hK x)

/-- The on-site charges, as local charges, have norms at most `|m|` when `‖q_v‖ ≤ m`. -/
theorem norm_onSiteCharge_le {q : V → Matrix n n ℂ} {m : ℝ} (hm : ∀ v, ‖q v‖ ≤ m)
    (Z : Finset V) : ‖onSiteCharge q Z‖ ≤ |m| := by
  rcases onSiteCharge_cases q Z with ⟨v, -, h⟩ | h <;> rw [h]
  · exact (hm v).trans (le_abs_self m)
  · rw [norm_zero]
    exact abs_nonneg m

omit [DecidableEq V] in
/-- If the balls of radius `R` have at most `K` sites, a sum of terms `q_Z` over any family of
regions is at most `m (1 + |V| 2^K)` for a charge of range `R` with `‖q_Z‖ ≤ m`. -/
theorem HasChargeRange.norm_sum_le [Fintype V] {G : SimpleGraph V}
    {q : Finset V → Matrix n n ℂ} {R K : ℕ} (h : HasChargeRange G q R)
    (hK : ∀ x, (graphBall G x R).card ≤ K) {m : ℝ} (hm : ∀ Z, ‖q Z‖ ≤ m)
    (s : Finset (Finset V)) : ‖∑ Z ∈ s, q Z‖ ≤ m * (1 + Fintype.card V * 2 ^ K) := by
  classical
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm ∅)
  rw [← Finset.sum_filter_of_ne (p := fun Z ↦ q Z ≠ 0) fun _ _ h ↦ h]
  refine (_root_.norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ m fun Z _ ↦ hm Z).trans ?_)
  rw [nsmul_eq_mul, mul_comm]
  gcongr
  calc ((s.filter fun Z ↦ q Z ≠ 0).card : ℝ)
      ≤ (Finset.univ.powerset.filter fun Z ↦ q Z ≠ 0).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          fun Z _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ Z))
    _ ≤ 1 + Fintype.card V * 2 ^ K := by exact_mod_cast h.card_filter_ne_zero_le hK Finset.univ

omit [DecidableEq V] in
/-- If the balls of radius `R` have at most `K` sites, the charge of a region is at most
`m (1 + |V| 2^K)` for a charge of range `R` with `‖q_Z‖ ≤ m`. -/
theorem HasChargeRange.norm_totalCharge_le [Fintype V] {G : SimpleGraph V}
    {q : Finset V → Matrix n n ℂ} {R K : ℕ} (h : HasChargeRange G q R)
    (hK : ∀ x, (graphBall G x R).card ≤ K) {m : ℝ} (hm : ∀ Z, ‖q Z‖ ≤ m) (Γ : Finset V) :
    ‖totalCharge q Γ‖ ≤ m * (1 + Fintype.card V * 2 ^ K) :=
  h.norm_sum_le hK hm _

omit [Fintype n] [DecidableEq n] in
/-- On-site charges have range `0`. -/
theorem hasChargeRange_onSiteCharge (G : SimpleGraph V) (q : V → Matrix n n ℂ) :
    HasChargeRange G (onSiteCharge q) 0 := by
  intro Z hZ x hx y hy
  obtain ⟨v, rfl, -⟩ := (onSiteCharge_cases q Z).resolve_right hZ
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, SimpleGraph.edist_self]
  exact le_rfl

/-- **The splitting for charges of range `R`.** `exists_split` with the enlarged regions
`S_j' = N_R(S_j)`, the `R`-neighbourhoods of the strips, which are assumed disjoint.
arXiv:2001.06458, Section `sec: proof index`, eq. `commutations pm` (lines 600–616). -/
theorem IsLocalCharge.exists_split_of_hasChargeRange [Fintype V]
    {region : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {q : Finset V → Matrix n n ℂ}
    (hR : IsLocalNet region) (hq : IsLocalCharge region q)
    {G : SimpleGraph V} {R : ℕ} (hqR : HasChargeRange G q R) {Γ S₁ S₂ : Finset V}
    (hS : Disjoint (graphNeighborhood G S₁ R) (graphNeighborhood G S₂ R)) :
    ∃ (𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)) (Q₁ Qm Q₂ : Matrix n n ℂ),
      region S₁ ≤ 𝓐 ∧ 𝓐 ≤ region (graphNeighborhood G S₁ R) ∧ region S₂ ≤ 𝓑 ∧
      𝓑 ≤ region (graphNeighborhood G S₂ R) ∧
      (∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) ∧ totalCharge q Γ = Q₁ + Qm + Q₂ ∧ Q₁ ∈ 𝓐 ∧ Q₂ ∈ 𝓑 ∧
      (∀ A ∈ 𝓐, Commute A Qm) ∧ (∀ B ∈ 𝓑, Commute Qm B) ∧
      Q₁.IsHermitian ∧ Qm.IsHermitian ∧ Q₂.IsHermitian ∧
      hermitianUnitaryPath Q₁ (2 * Real.pi) = 1 ∧ hermitianUnitaryPath Qm (2 * Real.pi) = 1 ∧
      hermitianUnitaryPath Q₂ (2 * Real.pi) = 1 :=
  hq.exists_split hR hS subset_graphNeighborhood subset_graphNeighborhood
    (fun _ _ hZ hZS ↦ hqR.subset_graphNeighborhood hZ hZS)
    (fun _ _ hZ hZS ↦ hqR.subset_graphNeighborhood hZ hZS)

end LocalNet

variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ} {D D' : Finset V}

/-- **On-site charges with integer eigenvalues.** Bachmann, Bols, De Roeck and Fraas,
arXiv:1810.07351, eq. `A:IntegerCharge`. -/
structure IsOnSiteCharge (q : V → Matrix (Config X) (Config X) ℂ) : Prop where
  /-- The charge of a site is supported on the site. -/
  mem (v : V) : q v ∈ supportedOperators X {v}
  /-- The charge of a site is Hermitian. -/
  isHermitian (v : V) : (q v).IsHermitian
  /-- The eigenvalues of the charge of a site are integers. -/
  spectrum_subset (v : V) : spectrum ℂ (q v) ⊆ Set.range ((↑) : ℤ → ℂ)

namespace IsOnSiteCharge

/-- On-site charges are local charges in the net of supported operators. -/
theorem isLocalCharge (hq : IsOnSiteCharge q) :
    IsLocalCharge (supportedOperators X) (onSiteCharge q) :=
  isLocalCharge_onSiteCharge (isLocalNet_supportedOperators X) hq.mem hq.isHermitian
    hq.spectrum_subset

/-- The charge of a region is supported on the region. -/
theorem regionCharge_mem (hq : IsOnSiteCharge q) (D : Finset V) :
    regionCharge q D ∈ supportedOperators X D :=
  totalCharge_onSiteCharge q D ▸
    hq.isLocalCharge.totalCharge_mem (isLocalNet_supportedOperators X) D

theorem isHermitian_regionCharge (hq : IsOnSiteCharge q) (D : Finset V) :
    (regionCharge q D).IsHermitian :=
  totalCharge_onSiteCharge q D ▸ hq.isLocalCharge.isHermitian_totalCharge D

/-- The charges of two sites commute. -/
theorem commute (hq : IsOnSiteCharge q) (v w : V) : Commute (q v) (q w) := by
  simpa only [onSiteCharge_singleton] using hq.isLocalCharge.commute {v} {w}

/-- The charges of two regions commute. -/
theorem commute_regionCharge (hq : IsOnSiteCharge q) (D D' : Finset V) :
    Commute (regionCharge q D) (regionCharge q D') := by
  simpa only [totalCharge_onSiteCharge] using hq.isLocalCharge.commute_totalCharge D D'

/-- **The charge of a region has integer eigenvalues**, in the form `e^{2πi Q_D} = 1`. -/
theorem hermitianUnitaryPath_two_pi (hq : IsOnSiteCharge q) (D : Finset V) :
    hermitianUnitaryPath (regionCharge q D) (2 * Real.pi) = 1 :=
  totalCharge_onSiteCharge q D ▸ hq.isLocalCharge.hermitianUnitaryPath_two_pi D

end IsOnSiteCharge

end ManyBody
