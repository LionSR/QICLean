/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.WalshQuery
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# Coherent averaging of successive outputs

A stream of unit input blocks passes through an oracle circuit with a
private register initially at zero. Successive public outputs need not
be unitary. The Gram identities suffice to run any finite prefix.
Rectangular output windows and repeated two-point averages are read
from a single run, using different input and output isometries.

Compare Chen, Gao, Wang and Zhou, arXiv:2608.06094, §§5-7 and Appendix A.
They combine reuse circuits of different lengths. Here the combination
is performed on the public rows of one circuit.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumCircuit.Oracle

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {d m n q k i : ℕ}

local notation "Str" => (ι → Bool)
local notation "Op" => Matrix α α ℂ
local notation "Seq" => Str → ℕ → Op

/-- A parity of at most d bits, with either overall sign. -/
abbrev Port (ι : Type) (d : ℕ) := {S : Finset ι // S.card ≤ d} × Bool

/-- Action on one private component. -/
def portSign (l : Port ι d) (b : Str) : ℂ :=
  if l.2 then -parityOn l.1.val b else parityOn l.1.val b

/-- Conservation of the cross Gram matrices for each successive input,
after charging a batch of d oracle calls to the private components.
The positive private kernels start at zero. -/
def Passage (d : ℕ) (U V : Seq) : Prop :=
  ∃ K : ℕ → Port ι d → Kernel ι α,
    (∀ i l, (K i l).PosSemidef) ∧ (∀ l, K 0 l = 0) ∧
    ∀ i b c, (V b i)ᴴ * V c i + ∑ l, block b c (K (i + 1) l) =
      (U b i)ᴴ * U c i + ∑ l, (portSign l b * portSign l c) • block b c (K i l)

variable {U V W : (ι → Bool) → ℕ → Matrix α α ℂ}

omit [DecidableEq ι] [DecidableEq α] in
theorem Passage.refl (d : ℕ) (U : Seq) : Passage d U U := by
  exact ⟨fun _ _ ↦ 0,fun _ _ ↦ PosSemidef.zero,fun _ ↦ rfl,by simp⟩

omit [DecidableEq ι] [DecidableEq α] in
/-- Concatenate two passages by summing the Gram matrices. -/
theorem Passage.trans (hu : Passage d U V) (hv : Passage d V W) : Passage d U W := by
  obtain ⟨K,hk,h₀,h₁⟩ := hu
  obtain ⟨L,hl,h₀',h₂⟩ := hv
  refine ⟨fun i l ↦ K i l + L i l,fun i l ↦ (hk i l).add (hl i l),by simp [h₀,h₀'],?_⟩
  intro i b c
  simp only [map_add,smul_add,Finset.sum_add_distrib]
  rw [add_comm (∑ l, block b c (K (i + 1) l)),← add_assoc,h₂,add_right_comm,h₁,add_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem star_parityOn (S : Finset ι) (b : Str) : star (parityOn S b) = parityOn S b := by
  rw [Complex.star_def,parityOn,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem star_portSign (l : Port ι d) (b : Str) : star (portSign l b) = portSign l b := by
  unfold portSign
  split <;> simp [star_parityOn]

omit [Fintype ι] [DecidableEq ι] in
theorem portSign_mul_self (l : Port ι d) (b : Str) :
    portSign l b * portSign l b = 1 := by
  unfold portSign
  split <;> simp [parity_mul_self]

private def bundle {κ β γ : Type} (A : κ → Matrix β γ ℂ) :
    Matrix (κ × β) γ ℂ := fun x y ↦ A x.1 x.2 y

private theorem bundle_gram {κ β γ : Type} [Fintype κ] [Fintype β]
    (A B : κ → Matrix β γ ℂ) :
    (bundle A)ᴴ * bundle B = ∑ l, (A l)ᴴ * B l := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,bundle,conjTranspose_apply]

local notation "Row" => Matrix (α × Str) α ℂ
local notation "Priv" => (Port ι d × (α × Str))
local notation "Pub" => (Fin n × α)
local notation "Total" => (Pub ⊕ Priv)

private def labels : Total → Finset ι :=
  Sum.elim (fun _ ↦ ∅) (fun i ↦ i.1.1.val)

private def packet (X : Fin n → Op) (A : Port ι d → Row) : Matrix Total α ℂ :=
  fromRows (bundle X) (bundle A)

omit [DecidableEq α] in
private theorem packet_gram (X Y : Fin n → Op) (A B : Port ι d → Row) :
    (packet X A)ᴴ * packet Y B =
      (∑ i, (X i)ᴴ * Y i) + ∑ l, (A l)ᴴ * B l := by
  rw [packet,packet,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,bundle_gram,bundle_gram]

private theorem packet_phase (X : Fin n → Op) (A : Port ι d → Row) (b : Str) :
    parityGate labels b * packet X A =
      packet X (fun l ↦ parityOn l.1.val b • A l) := by
  ext u v
  rw [parityGate,diagonal_mul]
  cases u with
  | inl p =>
    change parityOn ∅ b * _ = _
    simp [parityOn,packet]
  | inr p => rfl

private theorem phased_gram (X Y : Fin n → Op) (A B : Port ι d → Row) (b c : Str) :
    (parityGate (labels (α := α) (n := n) (d := d)) b * packet X A)ᴴ *
      (parityGate (labels (α := α) (n := n) (d := d)) c * packet Y B) =
      (∑ i, (X i)ᴴ * Y i) +
        ∑ l, (portSign l b * portSign l c) • ((A l)ᴴ * B l) := by
  rw [packet_phase,packet_phase,packet_gram]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [conjTranspose_smul,star_parityOn,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [portSign]
  split <;> simp

private def prefixRows (V : Seq) (b : Str) (k : ℕ) (r : Fin n) : Op :=
  if r.val < k then V b r.val else 1

omit [DecidableEq ι] [Fintype ι] in
private theorem prefix_step (V : Seq) (b c : Str) (hk : k < n) :
    ∑ i : Fin n, (prefixRows V b (k + 1) i)ᴴ * prefixRows V c (k + 1) i =
      (∑ i : Fin n, (prefixRows V b k i)ᴴ * prefixRows V c k i) +
        ((V b k)ᴴ * V c k - 1) := by
  let j : Fin n := ⟨k,hk⟩
  rw [← Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin n)) j
    (fun _ ↦ (V b k)ᴴ * V c k - 1) (Finset.mem_univ _),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases he : j = i
  · subst i
    simp [prefixRows,j]
  have hn : i.val ≠ k := fun hi ↦ he (Fin.ext hi.symm)
  simp [prefixRows,he,show i.val < k + 1 ↔ i.val < k by omega]

private theorem Passage.packets (h : Passage d (fun _ _ ↦ 1) V) (n : ℕ) :
    ∃ A : ℕ → Str → Port ι d → Row, (∀ b, A 0 b = 0) ∧
      ∀ i < n, ∀ b c,
        (packet (prefixRows (n := n) V b (i + 1)) (A (i + 1) b))ᴴ *
          packet (prefixRows V c (i + 1)) (A (i + 1) c) =
        (parityGate (labels (α := α) (n := n) (d := d)) b *
          packet (prefixRows V b i) (A i b))ᴴ *
        (parityGate (labels (α := α) (n := n) (d := d)) c *
          packet (prefixRows V c i) (A i c)) := by
  obtain ⟨K,hk,hz,he⟩ := h
  choose A hA using fun i l ↦ factor_psd (hk i l)
  refine ⟨fun i b l ↦ A i l b,?_,?_⟩
  · intro b
    funext l
    exact conjTranspose_mul_self_eq_zero.mp (by rw [hA,hz,map_zero])
  intro i hi b c
  rw [packet_gram,phased_gram,prefix_step _ _ _ hi]
  simp only [hA]
  have hbc := he i b c
  rw [conjTranspose_one,Matrix.one_mul] at hbc
  rw [add_assoc,sub_add_eq_add_sub,hbc,add_sub_cancel_left]

omit [Fintype α] [DecidableEq α] in
private theorem iso_gram {P R : Type} [Fintype P] [Fintype R] [DecidableEq P]
    {J : Matrix R P ℂ} (h : J.IsIsometry) (A B : Matrix P α ℂ) :
    (J * A)ᴴ * (J * B) = Aᴴ * B := by
  rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,show Jᴴ * J = 1 from h,
    Matrix.one_mul]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem assemble [Finite α] [Finite ι] {P : Type} [Fintype P] [DecidableEq P]
    (I : P → Finset ι) (hI : ∀ p, (I p).card ≤ d) (hd : 0 < d)
    (M : ℕ → Str → Matrix P α ℂ) (hM : ∀ i < k, ∀ b c,
      (M (i + 1) b)ᴴ * M (i + 1) c =
        (parityGate I b * M i b)ᴴ * (parityGate I c * M i c)) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (a : R → Option ι)
      (J : Matrix R P ℂ) (W : Str → Matrix R R ℂ),
      J.IsIsometry ∧ PhaseWord a (k * d) W ∧
      ∀ b, W b * (J * M 0 b) = J * M k b := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨J,Z,hj,hz,hZ⟩ := parity_select I hI
  refine ⟨P × Option ι,inferInstance,inferInstance,Prod.snd,J,?_⟩
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 1,hj,?_,by simp⟩
    rw [zero_mul]
    exact .nil
  | succ k ih =>
    obtain ⟨Y,_,hy,he⟩ := ih fun i hi ↦ hM i (by omega)
    have hg (b c : Str) :
        (J * M (k + 1) b)ᴴ * (J * M (k + 1) c) =
          (Z b * (J * M k b))ᴴ * (Z c * (J * M k c)) := by
      rw [← Matrix.mul_assoc (Z b),← Matrix.mul_assoc (Z c),hZ,hZ,Matrix.mul_assoc,
        Matrix.mul_assoc J (parityGate I c),iso_gram hj,iso_gram hj]
      exact hM k (by omega) b c
    obtain ⟨S,hS,h⟩ := common_unitary hg
    refine ⟨fun b ↦ S * Z b * Y b,hj,?_,?_⟩
    · rw [Nat.succ_mul]
      exact hy.then_word (hz.post hd hS)
    intro b
    rw [Matrix.mul_assoc _ (Y b),he,Matrix.mul_assoc,h]

/-- Average a length-m output window starting at i, then apply q times
the two-point average of the current window and the window two later. -/
noncomputable def filtered (Y : ℕ → Op) (m : ℕ) : ℕ → ℕ → Op
  | 0, i => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, Y (i + k)
  | q + 1, i => (2 : ℝ)⁻¹ • (filtered Y m q i + filtered Y m q (i + 2))

private def selectRows (α : Type) [DecidableEq α] (i m : ℕ) (r : Fin n) :
    Matrix α α ℂ := if r.val ∈ Finset.Ico i (i + m) then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem select_gram (L : ℕ → Op) (hi : i + m ≤ n) :
    (∑ r : Fin n, (selectRows α i m r)ᴴ * L r.val) =
      ∑ r ∈ Finset.range m, L (i + r) := by
  have h : Finset.Ico i (i + m) ⊆ Finset.range n := by
    intro r hr
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hr).2.trans_le hi)
  simp only [selectRows,apply_ite conjTranspose,conjTranspose_one,conjTranspose_zero,
    ite_mul,Matrix.one_mul,Matrix.zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r ∈ Finset.Ico i (i + m) then L r else 0),
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h,
    Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

omit [Fintype ι] [DecidableEq ι] in
private theorem select_norm (α : Type) [Fintype α] [DecidableEq α] (hi : i + m ≤ n) :
    ∑ r : Fin n, (selectRows α i m r)ᴴ * selectRows α i m r = m • (1 : Matrix α α ℂ) := by
  let L (r : ℕ) := if r ∈ Finset.Ico i (i + m) then (1 : Matrix α α ℂ) else 0
  refine (select_gram L hi).trans ?_
  conv_rhs => rw [← Finset.card_range m,← Finset.sum_const]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp [L,Finset.mem_range.mp hr]

private theorem input_iso (hm : 0 < m) (hn : n = 4 * m) :
    (((Real.sqrt m)⁻¹ / 2) • packet (n := n) (d := d) (ι := ι)
      (fun _ ↦ (1 : Op)) 0).IsIsometry := by
  rw [IsIsometry,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,packet_gram]
  simp only [conjTranspose_one, Matrix.one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Pi.zero_apply,conjTranspose_zero,Matrix.zero_mul,smul_zero,add_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,hn]
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by positivity)
  have he : (Real.sqrt m)⁻¹ / 2 * ((Real.sqrt m)⁻¹ / 2) * (↑(4 * m : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
    nlinarith
  rw [he,one_smul]

private theorem window_read (V : Seq) (A : Str → Port ι d → Row)
    (hm : 0 < m) (hi : i + m ≤ k) (hk : k ≤ n) :
    ∃ R : Matrix Total α ℂ, R.IsIsometry ∧ ∀ b,
      Rᴴ * (((Real.sqrt m)⁻¹ / 2) • packet (prefixRows V b k) (A b)) =
        (2 : ℝ)⁻¹ • filtered (V b) m 0 i := by
  let c := (Real.sqrt m)⁻¹
  have hc : c * c = (m : ℝ)⁻¹ := by
    unfold c
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  refine ⟨c • packet (n := n) (d := d) (selectRows α i m) 0,?_,?_⟩
  · rw [IsIsometry,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,packet_gram,
      select_norm α (hi.trans hk)]
    simp only [Pi.zero_apply,conjTranspose_zero,Matrix.zero_mul,Finset.sum_const_zero,add_zero]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hc,inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0)]
  intro b
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,packet_gram]
  simp only [Pi.zero_apply,conjTranspose_zero,Matrix.zero_mul,Finset.sum_const_zero,add_zero]
  let L (r : ℕ) := if r < k then V b r else 1
  have hl : prefixRows (n := n) V b k = fun j ↦ L j.val := rfl
  rw [hl,select_gram L (hi.trans hk),filtered,smul_smul,smul_smul]
  have he : c * ((Real.sqrt m)⁻¹ / 2) = (2:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
    rw [← hc]
    change c * (c / 2) = _
    ring
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp [L,(Nat.add_lt_add_left (Finset.mem_range.mp hr) _).trans_le hi]

private theorem filtered_read (V : Seq) (A : Str → Port ι d → Row)
    (hm : 0 < m) (hi : i + m + 2 * q ≤ k) (hk : k ≤ n) :
    ∃ R : Matrix Total α ℂ, ‖R‖ ≤ 1 ∧ ∀ b,
      Rᴴ * (((Real.sqrt m)⁻¹ / 2) • packet (prefixRows V b k) (A b)) =
        (2 : ℝ)⁻¹ • filtered (V b) m q i := by
  induction q generalizing i with
  | zero =>
    obtain ⟨R,hR,hr⟩ := window_read V A hm (by omega : i + m ≤ k) hk
    exact ⟨R,l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hR,hr⟩
  | succ q ih =>
    obtain ⟨R,hR,hr⟩ := ih (i := i) (by omega)
    obtain ⟨S,hS,hs⟩ := ih (i := i + 2) (by omega)
    refine ⟨(2:ℝ)⁻¹ • (R + S),?_,fun b ↦ ?_⟩
    · rw [norm_smul,norm_inv,Real.norm_ofNat]
      linarith [norm_add_le R S]
    rw [conjTranspose_smul,star_trivial,conjTranspose_add,Matrix.smul_mul,Matrix.add_mul,
      hr,hs,← smul_add,filtered]

omit [Fintype ι] [DecidableEq ι] in
private theorem complete_output {P : Type} [Fintype P]
    (Y : Str → Matrix P P ℂ)
    {J K : Matrix P α ℂ} (hj : J.IsIsometry) (hk : ‖Kᴴ * K‖ ≤ 1) :
    ∃ J' K' : Matrix (P ⊕ α) α ℂ, J'.IsIsometry ∧ K'.IsIsometry ∧
      ∀ b, K'ᴴ * fromBlocks (Y b) 0 0 1 * J' = Kᴴ * Y b * J := by
  obtain ⟨T,ht⟩ := defect_sqrt hk
  refine ⟨fromRows J 0,fromRows K T,?_,?_,fun b ↦ ?_⟩
  · simpa [IsIsometry,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
      using hj
  · simpa [IsIsometry,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
      using ht
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.mul_assoc,fromBlocks_mul_fromRows,
    fromCols_mul_fromRows]

omit [DecidableEq ι] in
/-- A single word of d(i + m + 2q) calls encodes half the filtered
output. There is no controlled selection of different word lengths. -/
theorem Passage.filter_block (h : Passage d (fun _ _ ↦ 1) V) (hd : 0 < d)
    (hm : 0 < m) (hi : i + m + 2 * q ≤ 4 * m) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (a : P → Option ι)
      (Y : Str → Matrix P P ℂ) (J K : Matrix P α ℂ),
      J.IsIsometry ∧ K.IsIsometry ∧ PhaseWord a ((i + m + 2 * q) * d) Y ∧
      ∀ b, Kᴴ * Y b * J = (2 : ℝ)⁻¹ • filtered (V b) m q i := by
  classical
  let n := 4 * m
  let k := i + m + 2 * q
  obtain ⟨A,h₀,ha⟩ := h.packets n
  let M := fun j b ↦ packet (prefixRows (n := n) V b j) (A j b)
  have hl (u) : (labels (ι := ι) (n := n) (d := d) (α := α) u).card ≤ d := by
    rcases u with p | p
    · exact Nat.zero_le _
    exact p.1.1.property
  obtain ⟨P,_,_,a,B,Y,hb,hy,he⟩ := assemble _ hl hd M
    (k := k) (fun j hj ↦ ha j (hj.trans_le hi))
  let c := (Real.sqrt m)⁻¹ / 2
  let J := c • packet (n := n) (d := d) (ι := ι) (fun _ ↦ (1 : Op)) 0
  have hj : J.IsIsometry := input_iso hm rfl
  obtain ⟨R,hr,hr'⟩ := filtered_read V (A k) hm (le_refl (i + m + 2 * q)) hi
  have hn : ‖(B * R)ᴴ * (B * R)‖ ≤ 1 := by
    rw [iso_gram hb,l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hr
  obtain ⟨J',K',hj',hk',hE⟩ := complete_output Y (IsIsometry.mul B J hb hj) hn
  refine ⟨_,_,_,_,_,J',K',hj',hk',hy.bypass α,fun b ↦ ?_⟩
  rw [hE,Matrix.mul_assoc]
  have hJ : J = c • M 0 b := by
    have hz : prefixRows (n := n) V b 0 = fun _ ↦ 1 := by ext; simp [prefixRows]
    simp [J,M,h₀,hz]
  rw [hJ,Matrix.mul_smul,Matrix.mul_smul,he,← Matrix.mul_smul,iso_gram hb]
  exact hr' b

omit [DecidableEq ι] in
/-- Contraction of the block controls every such average, including
intermediate times of a passage. -/
theorem Passage.filter_norm (h : Passage d (fun _ _ ↦ 1) V) (hd : 0 < d)
    (hm : 0 < m) (hi : i + m + 2 * q ≤ 4 * m) (b : Str) :
    ‖filtered (V b) m q i‖ ≤ 2 := by
  obtain ⟨P,_,_,a,Y,J,K,hj,hk,hy,he⟩ := h.filter_block hd hm hi
  have hn := block_norm (hy.unitary b) hj hk
  rwa [he,norm_smul,norm_inv,Real.norm_ofNat,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_one] at hn

omit [DecidableEq ι] in
/-- One amplification step gives an ordinary block of the target
unitary with at most twice the approximation error. -/
theorem Passage.filter_query (h : Passage d (fun _ _ ↦ 1) V) (hd : 0 < d)
    (hm : 0 < m) (hi : i + m + 2 * q ≤ 4 * m)
    {T : Str → Op} {δ : ℝ} (ht : ∀ b, T b ∈ unitary _)
    (he : ∀ b, ‖filtered (V b) m q i - T b‖ ≤ δ) :
    BlockQuery T (3 * ((i + m + 2 * q) * d)) (2 * δ) := by
  obtain ⟨P,_,_,a,Y,J,K,hj,hk,hy,hY⟩ := h.filter_block hd hm hi
  refine ⟨_,_,_,_,_,_,_,hj,hk,hy.amplify (by positivity) hj hk,fun b ↦ ?_⟩
  refine (amplify_error (hy.unitary b) hj hk (ht b)).trans ?_
  rw [hY,← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  exact mul_le_mul_of_nonneg_left (he b) (by norm_num)

end QuantumCircuit.Oracle
