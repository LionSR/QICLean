/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.BoxVelocity
public import QICLean.ManyBody.Dynamics.Echo

/-!
# Local simulation in anisotropic boxes

A single truncated program simulates every observable at a fixed site, for every input string.
In finite boxes the simulation requires at most a constant times
min(n+1, 1+vT) ∏ᵢ min(dᵢ+1, 1+rT) sites at fixed accuracy. Here v is the balanced speed
and r bounds transverse couplings. The constant depends only on dimension and accuracy.

The two types of boundary term are estimated separately. At the longitudinal cutoff
the factor jT from a weak edge cancels the cost of widening the ball by r/v. This avoids
a logarithmic loss as the ratio r/j grows.

For a matching lower bound we also reach a constant fraction of this volume from one site.
A single echo then probes m bits per reached site whenever 2πm ≤ rT and there are at least
two transverse sites.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink.Fibre

variable {Y E ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype E]
    {F : Fibre Y E} {n p D l k : ℕ} {b j r T : ℝ} {h : Y → ℝ} {x : Vertex Y n}

/-- A longitudinal interval times a transverse ball. -/
def region (F : Fibre Y E) (x : Vertex Y n) (l k : ℕ) : Finset (Vertex Y n) :=
  (path n).ball x.1 l ×ˢ F.ball x.2 k

omit [DecidableEq Y] [Fintype E] in
/-- Membership in the simulation region. -/
theorem mem_region {z : Vertex Y n} :
    z ∈ F.region x l k ↔ pathDist x.1 z.1 ≤ l ∧ F.radius x.2 z.2 ≤ k := by
  rw [region, Finset.mem_product, mem_ball, mem_ball]
  rfl

private theorem cross_long {hh : ∀ y, 0 ≤ h y} {hr : 0 < r}
    {i : Fin n} {y : Y}
    (he : Sum.inl (i, y) ∈ crossingTerms (F.graph n hh hr).pair (F.region x l k)) :
    ∀ z ∈ (F.graph n hh hr).pair (Sum.inl (i, y)), l ≤ pathDist x.1 z.1 := by
  obtain ⟨⟨z,hz,hz'⟩,⟨w,hw,hw'⟩⟩ := mem_crossingTerms.mp he
  intro a ha
  simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at hz hw ha
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp only [mem_region, pathDist, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem cross_trans {hh : ∀ y, 0 ≤ h y} {hr : 0 < r}
    {i : Fin (n + 1)} {e : E}
    (he : Sum.inr (i, e) ∈ crossingTerms (F.graph n hh hr).pair (F.region x l k)) :
    ∀ z ∈ (F.graph n hh hr).pair (Sum.inr (i, e)), k ≤ F.radius x.2 z.2 := by
  obtain ⟨⟨z,hz,hz'⟩,⟨w,hw,hw'⟩⟩ := mem_crossingTerms.mp he
  intro a ha
  have h := F.step x.2 e
  simp only [LayeredGraph.pair, graph, Finset.mem_insert, Finset.mem_singleton] at hz hw ha
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp only [mem_region] at * <;> omega

omit [Fintype Y] [Fintype E] in
private theorem long_level (F : Fibre Y E) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r)
    (x : Vertex Y n) (l : ℕ) :
    Window.EdgeBound (F.graph n hh hr) (fun z ↦ (l : ℝ) - pathDist x.1 z.1) := by
  refine .of_endpoints ?_
  rintro (⟨i, y⟩ | ⟨i, e⟩)
  · rw [sub_sub_sub_cancel_left, abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add'] <;> norm_cast <;>
      simp only [graph, pathDist, Fin.val_succ, Fin.val_castSucc] <;> omega
  simp [graph]

omit [Fintype Y] [Fintype E] in
private theorem trans_level (F : Fibre Y E) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r)
    (x : Vertex Y n) (k : ℕ) :
    Window.EdgeBound (F.graph n hh hr) (fun z ↦ (k : ℝ) - F.radius x.2 z.2) := by
  refine .of_endpoints ?_
  rintro (⟨i, y⟩ | ⟨i, e⟩)
  · simp [graph]
  rw [sub_sub_sub_cancel_left, abs_sub_le_iff]
  have hs := F.step x.2 e
  constructor <;> rw [sub_le_iff_le_add'] <;> norm_cast <;> simp only [graph] <;> omega

variable [Nonempty Y] {X : Vertex Y n → Type*} [∀ z, Fintype (X z)] [∀ z, DecidableEq (X z)]
    {B : Matrix (Config X) (Config X) ℂ} {u : ι → Vertex Y n}
    {U : (ι → Bool) → Matrix (Config X) (Config X) ℂ} {S : Finset (Vertex Y n)}

private theorem Regular.boundary_estimate (g : F.Regular p D b)
    (hh : ∀ y, 0 ≤ h y) (hr : 0 < r) (hp : ∃ y, 0 < h y) (hj : ∀ y, h y ≤ j)
    (hb : B ∈ supportedOperators X {x}) {a c : ℝ}
    (ha : factor p D b * F.speed h r * T ≤ a) (hc : 16 * (D * r + 2 * j) * T ≤ c) :
    let h' (y : Y) := h y * Real.exp (a - l)
    let r' := r * Real.exp (c - k)
    let G' := F.graph n (h := h') (r := r')
      (fun y ↦ mul_nonneg (hh y) (Real.exp_pos _).le) (mul_pos hr (Real.exp_pos _))
    (F.graph n hh hr).BoundaryBound (F.region x l k) T B (fun e ↦ 2 * ‖B‖ * G'.weight e) := by
  intro h' r' G' e he t ht W hw A hA hn
  obtain ⟨P,hP,hW⟩ := hw.exists_control
  have ht' : t ∈ Icc (0 : ℝ) t := ⟨hw.nonneg,le_rfl⟩
  rw [← hW]
  obtain ⟨y,hy⟩ := hp
  have hj' := hy.trans_le (hj y)
  rcases e with ⟨i,z⟩|⟨i,e⟩
  · let L (a : Fin (n + 1)) : ℝ := l - (pathDist x.1 a : ℝ)
    have hx : L x.1 = l := by simp [L, pathDist]
    have h := g.comm_le_level hh hr ⟨y,hy⟩ hP ht' (ℓ := L) (F.long_level hh hr x l) hA
      (fun z hz ↦ sub_nonpos.mpr (Nat.cast_le.mpr (cross_long he z hz))) hb
    rw [hx] at h
    refine h.trans ?_
    change 2 * ‖A‖ * ‖B‖ * Real.exp _ ≤ 2 * ‖B‖ * (h' z)
    unfold h'
    rw [← mul_assoc, mul_right_comm (2 : ℝ)]
    have hn' := hh z
    have hv := hy.trans_le (F.weight_le_speed hh hr y)
    have hf : 0 < factor p D b := by have := g.size; unfold factor; positivity
    gcongr
    · exact hn
    exact (mul_le_mul_of_nonneg_left ht (mul_pos hf hv).le).trans ha
  have hd := g.positive
  have hm : 0 < D * r + 2 * j := by positivity
  have h := Window.incident_level (F.trans_level hh hr x k) hm
    (fun z ↦ (g.incident hh hr z).trans (by gcongr; exact hj _)) hP ht' hA
    (fun z hz ↦ sub_nonpos.mpr (Nat.cast_le.mpr (cross_trans he z hz))) hb
  rw [F.center, Nat.cast_zero, sub_zero] at h
  refine h.trans ?_
  change 2 * ‖A‖ * ‖B‖ * Real.exp _ ≤ 2 * ‖B‖ * (r * Real.exp _)
  rw [← mul_assoc, mul_right_comm (2 : ℝ)]
  gcongr
  · exact hn
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hc

/-- **Directional truncation.** Use the slow longitudinal speed on
longitudinal boundary edges only. The estimate remains weighted in
the original row strengths, allowing some rows to be inactive. -/
theorem Regular.truncate (g : F.Regular p D b) (hh : ∀ y, 0 ≤ h y) (hr : 0 < r)
    (hp : ∃ y, 0 < h y) (hj : ∀ y, h y ≤ j) (x : Vertex Y n) (l k : ℕ)
    (q : (F.graph n hh hr).Program X u S T U) {a c : ℝ}
    (ha : factor p D b * F.speed h r * T ≤ a) (hc : 16 * (D * r + 2 * j) * T ≤ c) :
    let R := F.region x l k
    ∃ W, (F.graph n hh hr).Program X u R T W ∧
      ∀ B ∈ supportedOperators X {x}, ∀ z,
        ‖(W z)ᴴ * B * W z - (U z)ᴴ * B * U z‖ ≤
          2 * ‖B‖ * (∑ y ∈ R, (D * (r * Real.exp (c - k)) +
            2 * (h y.2 * Real.exp (a - l)))) * T := by
  intro R
  obtain ⟨W,p',hw⟩ := q.truncate R
  refine ⟨W,p',fun B hB z ↦ ?_⟩
  have ht := (q.schedule (fun _ ↦ false)).nonneg
  have hb : B ∈ supportedOperators X R := by
    refine supportedOperators_mono (Finset.singleton_subset_iff.mpr ?_) hB
    rw [mem_region]
    simp [pathDist, F.center]
  have he := g.boundary_estimate hh hr hp hj hB ha hc (l := l) (k := k)
  refine (hw B hb _ he z).trans (mul_le_mul_of_nonneg_right ?_ ht)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact g.boundary (h := fun y ↦ h y * Real.exp (a - l))
    (r := r * Real.exp (c - k))
    (fun y ↦ mul_nonneg (hh y) (Real.exp_pos _).le) (mul_pos hr (Real.exp_pos _)) R

variable {ds : List ℕ} {v : ℝ}

omit [Nonempty Y] in
/-- Cardinality at all boundary positions and all scales, with each
direction clipped separately by its finite length. -/
theorem BoxGrowth.region_card (g : F.BoxGrowth ds) (x : Vertex Y n) (l k : ℕ) :
    ((F.region x l k).card : ℝ) ≤
      min ((n : ℝ) + 1) (2 * l + 1 : ℝ) * volume ds (2 * k + 1 : ℝ) := by
  rw [region, Finset.card_product, Nat.cast_mul]
  have h := (path_boxGrowth n).upper x.1 l
  simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  exact mul_le_mul h (g.upper _ _) (by positivity) (by positivity)

/-- Rate in the longitudinal direction, in units of the balanced velocity. -/
def longRate (q : ℕ) : ℝ := 23040 * (q : ℝ)^2 + 90

/-- Transverse rate for longitudinal strength at most r. -/
def transRate (q : ℕ) : ℝ := 32 * (q + 1 : ℝ)

private theorem BoxGrowth.long_le (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hb : Balanced ds j r v) :
    factor 1 (2 * ds.length) (12 * ds.length) * F.speed (fun _ ↦ j) r ≤
      longRate ds.length * v := by
  have he := mul_le_mul_of_nonneg_left (g.speed_le hj hr hb)
    (show 0 ≤ 15360 * (ds.length : ℝ)^2 + 60 by positivity)
  unfold factor longRate
  push_cast
  linarith only [he]

/-- Truncation in a finite box at arbitrary chosen distances. -/
theorem BoxGrowth.truncate (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hjr : j ≤ r) (hb : Balanced ds j r v) (x : Vertex Y n) (l k : ℕ)
    (p : (F.graph n (fun _ ↦ hj.le) hr).Program X u S T U) :
    let R := F.region x l k
    let a := longRate ds.length * v * T
    let c := transRate ds.length * r * T
    ∃ W, (F.graph n (fun _ ↦ hj.le) hr).Program X u R T W ∧
      ∀ B ∈ supportedOperators X {x}, ∀ z,
        ‖(W z)ᴴ * B * W z - (U z)ᴴ * B * U z‖ ≤ ‖B‖ *
          (4 * R.card * ((ds.length * r * T) * Real.exp (c - k) +
            (j * T) * Real.exp (a - l))) := by
  intro R a c
  have ht := (p.schedule (fun _ ↦ false)).nonneg
  have ha := mul_le_mul_of_nonneg_right (g.long_le hj hr hb) ht
  have hc : 16 * ((↑(2 * ds.length) : ℝ) * r + 2 * j) * T ≤ c := by
    unfold c transRate
    refine mul_le_mul_of_nonneg_right ?_ ht
    push_cast
    linarith
  obtain ⟨W,p',he⟩ := g.regular.truncate (fun _ ↦ hj.le) hr ⟨x.2,hj⟩
    (j := j) (fun _ ↦ le_rfl) x l k p ha hc
  refine ⟨W,p',fun B hB z ↦ (he B hB z).trans_eq ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  unfold R a c
  ring

private theorem rates (q : ℕ) : 1 ≤ transRate q ∧ transRate q ≤ longRate q := by
  unfold transRate longRate
  constructor <;> nlinarith [sq_nonneg ((q : ℝ) - 1/720)]

/-- Additive allowance in the half-radius for a relative tolerance
exp(-s). It depends only on s and the transverse dimension. -/
noncomputable def allowance (q : ℕ) (s : ℝ) : ℝ :=
  1 + s + Real.log (2 * longRate q * (q + 1 : ℝ)) +
    (q + 2 : ℝ) * Real.log (12 * (q + 2 : ℝ))

/-- The chosen radius with propagation exponent a and tolerance exp(-s). -/
noncomputable def cutoff (q : ℕ) (s a : ℝ) : ℕ := ⌈2 * (a + allowance q s)⌉₊

variable {q : ℕ} {s a c : ℝ}

private theorem allowance_one (q : ℕ) (hs : 0 ≤ s) : 1 ≤ allowance q s := by
  have hK := (rates q).1.trans (rates q).2
  have h₁ : 0 ≤ Real.log (2 * longRate q * (q + 1 : ℝ)) := Real.log_nonneg (by
    have hq : (0 : ℝ) ≤ q := by positivity
    nlinarith)
  have h₂ : 0 ≤ Real.log (12 * (q + 2 : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg
    (α := ℝ) q)])
  unfold allowance
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)

private theorem cutoff_bounds (q : ℕ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    1 ≤ (cutoff q s a : ℝ) ∧ a ≤ (cutoff q s a : ℝ) ∧
      (cutoff q s a : ℝ) ≤ 2 * (a + allowance q s) + 1 := by
  have h := allowance_one q hs
  have h₁ : 2 * (a + allowance q s) ≤ (cutoff q s a : ℝ) := Nat.le_ceil _
  exact ⟨by linarith, by linarith, (Nat.ceil_lt_add_one (by linarith)).le⟩

private theorem cutoff_scale (q : ℕ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {b : ℝ} (hb : 1 ≤ b) (h : c ≤ b * a) :
    (cutoff q s c : ℝ) ≤ 2 * b * cutoff q s a := by
  have h₁ := allowance_one q hs
  have h₂ : 2 * (a + allowance q s) ≤ (cutoff q s a : ℝ) := Nat.le_ceil _
  have h₃ := (cutoff_bounds q hs hc).2.2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ b)
  nlinarith [(cutoff_bounds q hs ha).1]

private theorem balanced_le (hb : Balanced ds j r v) (hj : 0 < j) (hjr : j ≤ r) : v ≤ r := by
  by_contra! hv
  have hv' := hj.trans_le hb.1
  have h := hb.2
  rw [max_eq_left ((div_lt_one hv').mpr hv).le, volume_one, mul_one] at h
  linarith

private theorem cutoff_exp (q : ℕ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    let x : ℝ := cutoff q s a
    longRate q * (q + 1 : ℝ) * (6 * x) ^ (q + 2) * Real.exp (a - x) ≤ Real.exp (-s) / 2 := by
  intro x
  have hx : 1 ≤ x := (cutoff_bounds _ hs ha).1
  have hl : 2 * (a + allowance q s) ≤ x := Nat.le_ceil _
  have hK := (rates q).1.trans (rates q).2
  have hK' : 0 < longRate q := by linarith
  let d := q + 2
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  have hx' : 0 < x := by linarith
  have hpow : (6 * x) ^ d ≤ Real.exp (d * Real.log (12 * d) + x / 2) := by
    have h : 6 * x ≤ 12 * d * Real.exp (x / (2 * d)) :=
      calc
        _ = 12 * d * (x / (2 * d)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (x / (2 * d))]) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h d).trans_eq ?_
    rw [Real.exp_add, mul_pow, Real.exp_natCast_mul, Real.exp_log (by positivity),
      ← Real.exp_natCast_mul]
    congr 2
    field_simp
  have hfac : 0 < 2 * longRate q * (q + 1 : ℝ) := by positivity
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = 2 * longRate q * (q + 1 : ℝ) * (6 * x) ^ d * Real.exp (a - x) := by
      unfold d; ring
    _ ≤ 2 * longRate q * (q + 1 : ℝ) * Real.exp (d * Real.log (12 * d) + x / 2) *
        Real.exp (a - x) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_log hfac, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      unfold allowance at hl
      unfold d
      push_cast
      linarith

private theorem scaled_prefactor {z x y L M N : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hM : 0 ≤ M) (hvol : N ≤ (2 * L + 1) * volume ds M)
    (hl : L ≤ 2 * longRate ds.length * x) (hm : M ≤ 6 * x * y)
    (ht : z * volume ds y ≤ (ds.length + 1 : ℝ) * x) :
    4 * N * z ≤ longRate ds.length * (ds.length + 1 : ℝ) * (6 * x) ^ (ds.length + 2) := by
  let q := ds.length
  have hK := (rates q).1.trans (rates q).2
  have hx' : 0 < x := by linarith
  have hK' : 0 < longRate q := by linarith
  have h₀ : 2 * L + 1 ≤ 6 * longRate q * x := by
    change L ≤ 2 * longRate q * x at hl
    nlinarith
  have h₁ := volume_scale ds hy hM (by linarith : 1 ≤ 6 * x) hm
  have h₂ := hvol.trans (mul_le_mul h₀ h₁ (volume_nonneg ds hM) (by positivity))
  calc
    _ ≤ 4 * (6 * longRate q * x * ((6 * x) ^ q * volume ds y)) * z := by gcongr
    _ = (4 * (6 * longRate q * x) * (6 * x) ^ q) * (z * volume ds y) := by ring
    _ ≤ (4 * (6 * longRate q * x) * (6 * x) ^ q) * ((q + 1 : ℝ) * x) := by
      gcongr
    _ ≤ _ := by
      change _ ≤ longRate q * (q + 1 : ℝ) * (6 * x) ^ (q + 2)
      rw [pow_add]
      nlinarith only [show 0 ≤ longRate q * (q + 1 : ℝ) * (6 * x) ^ q * x ^ 2 by positivity]

private theorem cutoff_error (hj : 0 < j) (hr : 0 < r) (hjr : j ≤ r)
    (hb : Balanced ds j r v) (ht : 0 ≤ T) (hs : 0 ≤ s) {N : ℝ} :
    let q := ds.length
    let a := longRate q * v * T
    let c := transRate q * r * T
    let L : ℝ := cutoff q s a
    let M : ℝ := cutoff q s c
    N ≤ min ((n : ℝ) + 1) (2 * L + 1) * volume ds (2 * M + 1) →
    4 * N * (q * r * T * Real.exp (c - M) + j * T * Real.exp (a - L)) ≤ Real.exp (-s) := by
  intro q a c L M hN
  have hK := (rates q).1.trans (rates q).2
  have hG := (rates q).1
  have hK' : 0 < longRate q := by linarith
  have hG' : 0 < transRate q := by linarith
  have hv := hj.trans_le hb.1
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hL : 1 ≤ L := (cutoff_bounds q hs ha).1
  have hM : 1 ≤ M := (cutoff_bounds q hs hc).1
  have hL' : 0 < L := by linarith
  have hM' : 0 < M := by linarith
  have h₁ : v * T ≤ L := by
    refine le_trans ?_ (cutoff_bounds q hs ha).2.1
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hv.le hK) ht
  have h₂ : r * T ≤ M := by
    refine le_trans ?_ (cutoff_bounds q hs hc).2.1
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le hG) ht
  let A := max 1 (r / v)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 < A := by linarith
  have h₃ : M ≤ 2 * A * L := by
    apply cutoff_scale q hs ha hc hA
    have hrv : r ≤ A * v := (div_le_iff₀ hv).mp (le_max_right _ _)
    unfold a c
    rw [← mul_assoc A, mul_left_comm A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (rates q).2 hrv hr.le hK'.le) ht
  have h₄ : L ≤ 2 * longRate q * M := by
    apply cutoff_scale q hs hc ha hK
    unfold a c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (balanced_le hb hj hjr) ht).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le hG) ht)) hK'.le
  have hvol := hN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (volume_nonneg ds (by positivity)))
  have hp₁ : 4 * N * (j * T) ≤ longRate q * (q + 1 : ℝ) * (6 * L) ^ (q + 2) := by
    refine scaled_prefactor (y := A) hL (by positivity) hA'.le (by positivity) hvol ?_ ?_ ?_
    · exact le_mul_of_one_le_left hL'.le (by change 1 ≤ 2 * longRate q; linarith)
    · nlinarith
    rw [mul_right_comm, show j * volume ds A = v from hb.2.symm]
    exact h₁.trans (le_mul_of_one_le_left hL'.le (by simp))
  have hp₂ : 4 * N * (q * r * T) ≤ longRate q * (q + 1 : ℝ) * (6 * M) ^ (q + 2) := by
    refine scaled_prefactor (y := 1) hM (by positivity) zero_le_one (by positivity)
      hvol h₄ (by linarith) ?_
    rw [volume_one, mul_one, mul_assoc]
    change q * (r * T) ≤ (q + 1 : ℝ) * M
    gcongr; linarith
  rw [mul_add, ← mul_assoc (4 * N) _ (Real.exp (c - M)),
    ← mul_assoc (4 * N) _ (Real.exp (a - L))]
  exact (add_le_add
    ((mul_le_mul_of_nonneg_right hp₂ (Real.exp_pos _).le).trans (cutoff_exp q hs hc))
    ((mul_le_mul_of_nonneg_right hp₁ (Real.exp_pos _).le).trans
      (cutoff_exp q hs ha))).trans_eq (add_halves _)

/-- The region retained for local simulation at tolerance exp(-s). -/
noncomputable def lightBox (F : Fibre Y E) (x : Vertex Y n) (q : ℕ) (v r T s : ℝ) :=
  F.region x (cutoff q s (longRate q * v * T)) (cutoff q s (transRate q * r * T))

/-- Uniform truncation including the short-time and strongly anisotropic regimes.
All strings and all observables at the site share one program. -/
theorem BoxGrowth.simulate (g : F.BoxGrowth ds) (hj : 0 < j) (hr : 0 < r)
    (hjr : j ≤ r) (hb : Balanced ds j r v) (hs : 0 ≤ s) (x : Vertex Y n)
    (p : (F.graph n (fun _ ↦ hj.le) hr).Program X u S T U) :
    ∃ W, (F.graph n (fun _ ↦ hj.le) hr).Program X u
      (F.lightBox x ds.length v r T s) T W ∧
      ∀ B ∈ supportedOperators X {x}, ∀ z,
        ‖(W z)ᴴ * B * W z - (U z)ᴴ * B * U z‖ ≤ ‖B‖ * Real.exp (-s) := by
  obtain ⟨W,p',he⟩ := g.truncate hj hr hjr hb x (cutoff ds.length s (longRate ds.length * v * T))
    (cutoff ds.length s (transRate ds.length * r * T)) p
  have ht := (p.schedule (fun _ ↦ false)).nonneg
  refine ⟨W,p',fun B hB z ↦ (he B hB z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (cutoff_error hj hr hjr hb ht hs (g.region_card x _ _)) (norm_nonneg _)

/-- Number of sites up to dimension-dependent constants at fixed error. -/
noncomputable def coneVolume (ds : List ℕ) (n : ℕ) (v r T : ℝ) : ℝ :=
  min ((n : ℝ) + 1) (1 + v * T) * volume ds (1 + r * T)

/-- Dimension- and error-dependent enlargement factor. -/
noncomputable def enlargement (q : ℕ) (s : ℝ) : ℝ :=
  (4 * (longRate q + allowance q s) + 3) *
    (4 * (transRate q + allowance q s) + 3) ^ q

private theorem cutoff_le (q : ℕ) (hs : 0 ≤ s) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    1 ≤ 4 * (a + allowance q s) + 3 ∧
    (2 * cutoff q s (a * x) + 1 : ℝ) ≤ (4 * (a + allowance q s) + 3) * (1 + x) := by
  have h₁ := allowance_one q hs
  have h₂ := (cutoff_bounds q hs (mul_nonneg (zero_le_one.trans ha) hx)).2.2
  constructor
  · linarith
  nlinarith

private theorem min_scale {x y c : ℝ} (n : ℕ) (hc : 1 ≤ c) (h : y ≤ c * x) :
    min ((n : ℝ) + 1) y ≤ c * min ((n : ℝ) + 1) x := by
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hc)]
  exact min_le_min (le_mul_of_one_le_left (by positivity) hc) h

omit [Nonempty Y] in
/-- There is no size, time or coupling ratio in the enlargement constant. -/
theorem BoxGrowth.lightBox_card (g : F.BoxGrowth ds) (x : Vertex Y n)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : 0 ≤ T) (hs : 0 ≤ s) :
    ((F.lightBox x ds.length v r T s).card : ℝ) ≤
      enlargement ds.length s * coneVolume ds n v r T := by
  let q := ds.length
  have hK := (rates q).1.trans (rates q).2
  have hG := (rates q).1
  have h₁ := cutoff_le q hs hK (mul_nonneg hv ht)
  have h₂ := cutoff_le q hs hG (mul_nonneg hr ht)
  rw [← mul_assoc (longRate q)] at h₁
  rw [← mul_assoc (transRate q)] at h₂
  refine le_trans (g.region_card x _ _) ?_
  have he := volume_scale ds (by positivity) (by positivity) h₂.1 h₂.2
  refine (mul_le_mul (min_scale n h₁.1 h₁.2) he (volume_nonneg _ (by positivity))
    (mul_nonneg (zero_le_one.trans h₁.1) (by positivity))).trans_eq ?_
  unfold coneVolume enlargement q
  ring

omit [Nonempty Y] in
/-- Load at most m per site gives a uniform bound on the number of input
bits that the truncated Hamiltonian can read. -/
theorem BoxGrowth.card_addresses [Fintype ι] (g : F.BoxGrowth ds)
    (x : Vertex Y n) (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : 0 ≤ T) (hs : 0 ≤ s)
    {m : ℕ} (hm : ∀ z, (Finset.univ.filter fun i ↦ u i = z).card ≤ m) :
    ((LayeredGraph.addresses u (F.lightBox x ds.length v r T s)).card : ℝ) ≤
      m * (enlargement ds.length s * coneVolume ds n v r T) := by
  have hc := LayeredGraph.card_addresses_le (S := F.lightBox x ds.length v r T s) hm
  rw [mul_comm] at hc
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (g.lightBox_card x hv hr ht hs) (by positivity)

/-- A common divisor for the two probe radii. -/
noncomputable def probeScale (q : ℕ) := Real.pi * (3 * (q : ℝ) + 1)

private theorem probe_floor {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    (⌊x / c⌋₊ : ℝ) * c ≤ x ∧ 1 + x ≤ (1 + c) * (⌊x / c⌋₊ + 1 : ℝ) := by
  have h₁ := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hx hc.le))
  have h₂ := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (x / c))
  have h₃ := Nat.cast_nonneg (α := ℝ) ⌊x / c⌋₊
  exact ⟨h₁, by linarith⟩

omit [Nonempty Y] in
/-- The product of clipped intervals is covered at the cost of q steps
per transverse layer. -/
theorem BoxGrowth.region_lower (g : F.BoxGrowth ds) (x : Vertex Y n) (l w : ℕ) :
    min ((n : ℝ) + 1) (l + 1 : ℝ) * volume ds (w + 1 : ℝ) ≤
      ((F.region x l (ds.length * w)).card : ℝ) := by
  rw [region, Finset.card_product, Nat.cast_mul]
  have h := (path_boxGrowth n).lower x.1 l
  simp only [volume, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, List.length_cons, List.length_nil, zero_add, one_mul] at h
  exact mul_le_mul h (g.lower _ _) (volume_nonneg _ (by positivity)) (by positivity)

omit [Nonempty Y] in
private theorem BoxGrowth.reach_card (g : F.BoxGrowth ds) (x : Vertex Y n)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (ht : 0 ≤ T) :
    let q := ds.length
    let c := probeScale q
    let l := ⌊v * T / c⌋₊
    let w := ⌊r * T / c⌋₊
    coneVolume ds n v r T ≤ (1 + c) ^ (q + 1) *
      (F.region x l (q * w)).card := by
  intro q c l w
  have hc : 0 < c := by unfold c probeScale; positivity
  have hc' : 1 ≤ 1 + c := by linarith
  have h₁ := min_scale n hc' (probe_floor (mul_nonneg hv ht) hc).2
  have h₂ := volume_scale ds (by positivity) (by positivity) hc'
    (probe_floor (mul_nonneg hr ht) hc).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.region_lower x l w) (by positivity))
  refine (mul_le_mul h₁ h₂ (volume_nonneg _ (by positivity)) (by positivity)).trans_eq ?_
  change (1+c) * min ((n : ℝ)+1) (l+1 : ℝ) *
    ((1+c)^q * volume ds (w+1 : ℝ)) = _
  ring

private theorem reach_time {t : ℝ} {l w : ℕ} (hv : 0 < v) (hr : 0 < r)
    (hl : (l : ℝ) * probeScale q ≤ v * T) (hw : (w : ℝ) * probeScale q ≤ r * T)
    (ht : t * v ≤ (2 * q + 1 : ℝ) * Real.pi * l / 4) :
    4 * (t + ↑(q * w) * (Real.pi / 4 * r⁻¹)) ≤ T := by
  have hc : 0 < probeScale q := by unfold probeScale; positivity
  have h₁ : 4 * t * probeScale q ≤ (2 * q + 1 : ℝ) * Real.pi * T := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [mul_le_mul_of_nonneg_right ht hc.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ (2 * q + 1 : ℝ) * Real.pi by positivity)]
  have h₂ : 4 * ↑(q * w) * (Real.pi / 4 * r⁻¹) * probeScale q ≤ (q : ℝ) * Real.pi * T := by
    apply le_of_mul_le_mul_right _ hr
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) q)]
  apply le_of_mul_le_mul_right _ hc
  unfold probeScale at *
  linarith only [h₁,h₂]

omit [Nonempty Y] in
/-- A matching number of probes, reached in a quarter of the time
budget. This holds even if some dimensions have saturated. -/
theorem BoxGrowth.reach (g : F.BoxGrowth ds) (n : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T) :
    ∃ (R : Finset (Vertex Y n)) (t : ℝ),
      coneVolume ds n v r T ≤ (1 + probeScale ds.length) ^ (ds.length + 1) * R.card ∧
      4 * t ≤ T ∧ (F.graph n (fun _ ↦ hj.le) hr).Fanout (line n y 0) R t := by
  let q := ds.length
  let c := probeScale q
  let l := ⌊v * T / c⌋₊
  let w := ⌊r * T / c⌋₊
  have hv := hj.trans_le hb.1
  have hc : 0 < c := by unfold c probeScale; positivity
  have hl := (probe_floor (mul_nonneg hv.le ht) hc).1
  have hw := (probe_floor (mul_nonneg hr.le ht) hc).1
  obtain ⟨t,ht',hp⟩ := g.connects_segment (Nat.zero_le (min n l)) (min_le_left _ _) hj hr hb y
  have hl' : (↑(min n l) : ℝ) * c ≤ v * T :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right n l)) hc.le) hl
  rw [Nat.sub_zero] at ht'
  refine ⟨_, _, g.reach_card (line n y 0) hv.le hr.le ht,
    reach_time hv hr hl' hw ht', F.fanout_segment hp ?_⟩
  intro z hz
  obtain ⟨h₁, h₂⟩ := mem_region.mp hz
  simp only [line, pathDist, Nat.zero_min, Nat.zero_sub, Nat.sub_zero, zero_add] at h₁
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min (Nat.le_of_lt_succ z.1.isLt) h₁⟩,
    (g.distance y z.2).le.trans h₂⟩

/-- At most m distinct time records at any one site. -/
theorem probe_load {V ι : Type*} [DecidableEq V] [Fintype ι] {u : ι → V}
    (hu : Function.Injective u) (m : ℕ) (z : V) :
    (Finset.univ.filter fun i : Fin m × ι ↦ u i.2 = z).card ≤ m := by
  have he : (Finset.univ : Finset (Fin m)).card = m := by simp
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) he.le
  · intro a _
    exact Finset.mem_univ _
  intro a ha b hb h
  refine Prod.ext h (hu ?_)
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

open LayeredGraph QuantumCircuit

omit [Nonempty Y] in
/-- The same product input and preparation work with any number of
time records satisfying the time budget. The measured site can lie
on any row of the initial column. -/
theorem BoxGrowth.parity_program [Nontrivial Y] (g : F.BoxGrowth ds) (n : ℕ) (y : Y)
    (hj : 0 < j) (hr : 0 < r) (hb : Balanced ds j r v) (ht : 0 ≤ T)
    {A Z : Matrix (Fin 2) (Fin 2) ℂ} (f : Frame A Z) :
    ∃ (R : Finset (Vertex Y n)) (t : ℝ) (W : Matrix (Config fun _ : Vertex Y n ↦ Fin 2)
      (Config fun _ : Vertex Y n ↦ Fin 2) ℂ) (φ : Vertex Y n → Fin 2 → ℂ),
      coneVolume ds n v r T ≤ (1 + probeScale ds.length) ^ (ds.length + 1) * R.card ∧
      Schedule (F.graph n (fun _ ↦ hj.le) hr).Allowed t W ∧
      (∀ z, star (φ z) ⬝ᵥ φ z = 1) ∧
      ∀ m : ℕ, 2 * Real.pi * m ≤ r * T →
        2 * t + m * (Real.pi / r) ≤ T ∧
        (F.graph n (fun _ ↦ hj.le) hr).Program (fun _ ↦ Fin 2)
          (fun i : Fin m × ↥R ↦ i.2.val) Finset.univ
          (2 * t + m * (Real.pi / r)) (echo W Subtype.val Z r) ∧
        ∀ b : Fin m × ↥R → Bool, meanIn (placeAt (line n y 0) A)
          (echo W Subtype.val Z r b *ᵥ productVector φ) = ∏ i, if b i then -1 else 1 := by
  obtain ⟨R,t,hR,ht',hp⟩ := g.reach n y hj hr hb ht
  obtain ⟨W,φ,hW,hφ,he⟩ := hp.parity_echo (u := fun i : ↥R ↦ i.val) (fun i ↦ i.property)
    Subtype.val_injective (fun i ↦ F.transverse_edge _ hr i.val) hr f
  refine ⟨R,t,W,φ,hR,hW,hφ,fun m hm ↦ ⟨?_,he m⟩⟩
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hr]
  linarith only [hm, mul_le_mul_of_nonneg_right ht' hr.le]

end ManyBody.WeakLink.Fibre
