/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CurrentWeight
public import QICLean.ManyBody.ChargeTransport.CutCover
import Mathlib.Tactic.Ring

/-!
# A joint moment for current and propagation

For a current supported in a boundary region, charge every initial
site against the opposite side of the cut. The moment of a single
interaction pays for the current norm and for propagation up to
the exterior. An omitted current can use the same moment directly.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

/-- Total weighted incidence of a single support. -/
noncomputable def termMoment (G : SimpleGraph V) (W : ℕ → ℝ) (R : ℕ) (S : Finset V) (a : ℝ) :
    ℝ := ∑ x ∈ S, a * ∑ y ∈ S, W (capDistance R (G.edist x y))

omit [DecidableEq V] [Fintype V] in
theorem termMoment_nonneg (hW : IsRadialWeight W) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ termMoment G W R S a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ (hW.pos _).le)

theorem HasSiteMoment.sum_termMoment_le [Fintype ι] {a : ι → ℝ}
    (h : HasSiteMoment G T a W b) (R : ℕ) :
    ∑ i, termMoment G W R (T i) (a i) ≤ Fintype.card V * b := by
  have he : ∑ i, termMoment G W R (T i) (a i) =
      ∑ x, siteSum T a (fun y ↦ W (capDistance R (G.edist x y))) x := by
    simp only [siteSum, Finset.sum_filter]
    rw [Finset.sum_comm (γ := V)]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, termMoment]
  rw [he]
  exact (Finset.sum_le_sum fun x _ ↦ h R x).trans_eq (by simp)

omit [Fintype V] [DecidableEq V] in
private theorem far_sum {S' : Finset V} {a : ℝ} (hW : IsRadialWeight W) (ha : 0 ≤ a)
    (hs : S' ⊆ S) (hf : ∀ x ∈ S', ∃ y ∈ S, (R : ℕ∞) ≤ G.edist x y) :
    S'.card * a * W R ≤ termMoment G W R S a := by
  calc
    _ = ∑ _x ∈ S', a * W R := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ x ∈ S', a * ∑ y ∈ S, W (capDistance R (G.edist x y)) := by
      refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ ha
      obtain ⟨y, hy, hd⟩ := hf x hx
      exact le_trans (by rw [capDistance_of_le hd])
        (Finset.single_le_sum (f := fun z ↦ W (capDistance R (G.edist x z)))
          (fun _ _ ↦ (hW.pos _).le) hy)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
      mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ (hW.pos _).le)

variable {Φ : Interaction X T}

theorem IsCutCover.norm_current_missed
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hc : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hd : ¬ T i ⊆ D) (he : ¬ T i ⊆ E) :
    ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * termMoment G W R (T i) (Φ.multiWeight i) / W R := by
  rw [le_div_iff₀ (hW.pos _)]
  have key (S : Finset V) (hs : S ⊆ T i)
      (hf : ∀ x ∈ S, ∃ y ∈ T i, (R : ℕ∞) ≤ G.edist x y)
      (hc' : ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
        2 * m * S.card * Φ.multiWeight i) :
      ‖chargeCurrent Φ (regionCharge q) Γ i‖ * W R ≤
        2 * m * termMoment G W R (T i) (Φ.multiWeight i) := by
    refine (mul_le_mul_of_nonneg_right hc' (hW.pos _).le).trans ?_
    rw [mul_assoc (2 * m), mul_assoc (2 * m)]
    exact mul_le_mul_of_nonneg_left (far_sum hW (Φ.multiWeight_nonneg _) hs hf) (by positivity)
  rcases h.far hd he with hf | hf
  · exact key _ Finset.inter_subset_right
      (fun x hx ↦ (hf x hx).imp fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
      (norm_chargeCurrent_le_inter hq hm hm₀ hc Γ)
  exact key _ Finset.sdiff_subset
    (fun x hx ↦ (hf x hx).imp fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    (norm_chargeCurrent_le_sdiff hq hm hm₀ hc Γ)

theorem IsCutCover.escape_mul_norm_current
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hq : IsOnSiteCharge q) (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hc : Commute (Φ.term i) (regionCharge q Finset.univ))
    (hd : T i ⊆ D) :
    (∑ x ∈ T i, escapeWeight G D W R x) * ‖chargeCurrent Φ (regionCharge q) Γ i‖ ≤
      2 * m * termMoment G W R (T i) (Φ.multiWeight i) / W R := by
  rw [le_div_iff₀ (hW.pos _), Finset.sum_mul, Finset.sum_mul, termMoment, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  let B := (T i).filter fun y ↦ x ∈ Γ ↔ y ∉ Γ
  have hsum : B.card * (escapeWeight G D W R x * W R) ≤
      ∑ y ∈ T i, W (capDistance R (G.edist x y)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun y hy ↦
      h.weight hW (hd hx) ((Finset.mem_filter.mp hy).2)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ (hW.pos _).le
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_chargeCurrent_le_opposite hq hm hm₀ hc Γ x)
      hW.escape_pos.le) (hW.pos _).le).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (Φ.multiWeight_nonneg i)) (by positivity : 0 ≤ 2 * m))
  unfold B
  ring

end ManyBody
