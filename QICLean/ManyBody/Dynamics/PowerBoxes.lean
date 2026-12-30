/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LatticeLocalization
public import QICLean.ManyBody.Sites.Lattice.BoxSums
public import QICLean.ManyBody.Sites.Lattice.RectangularTorus

/-!
# Identical optimal error for open boxes and periodic boxes

Each class separately realizes every finite truncation of the infinite
lattice. The field dimensions, sites, and interaction order are unrestricted.
-/

@[expose] public section

open Real

namespace ManyBody

variable {d l : ℕ} {F : ℕ∞ → ℝ} {b t ε : ℝ}

/-- Sharp uniform bound for all open boxes of a fixed dimension. -/
theorem commutingSiteBound_boxes_iff (hF : ∀ r, 0 ≤ F r) (htop : F ⊤ = 0) (hb : 0 ≤ b) :
    (∀ (a c : Fin d → ℤ) (x : integerBox a c),
      CommutingSiteBound (integerBoxGraph a c) x l F b t ε) ↔
        localizationModulus t (latticeCapacity d l F b) ≤ ε := by
  constructor
  · intro h
    apply localizationModulus_latticeCapacity_le hF hb
    intro n
    obtain ⟨a, c, x, hx⟩ := integerBoxGraph.exists_full_ball d (n + l)
    exact CommutingSiteBound.shell_le (h a c x) hF hb n hx
  · exact fun h _ _ x ↦ commutingSiteBound_of_sphere_le hF htop hb
      (integerBoxGraph.card_sphere_le_lattice x) h

/-- Sharp uniform bound for all periodic boxes of a fixed dimension. -/
theorem commutingSiteBound_tori_iff (hF : ∀ r, 0 ≤ F r) (htop : F ⊤ = 0) (hb : 0 ≤ b) :
    (∀ (L : Fin d → ℕ) [∀ i, NeZero (L i)] (x : ∀ i, ZMod (L i)),
      CommutingSiteBound (rectangularTorusGraph L) x l F b t ε) ↔
        localizationModulus t (latticeCapacity d l F b) ≤ ε := by
  constructor
  · intro h
    apply localizationModulus_latticeCapacity_le hF hb
    intro n
    let L := fun _ : Fin d ↦ 2 * (n + l) + 1
    exact CommutingSiteBound.shell_le (h L 0) hF hb n fun r hr ↦
      rectangularTorusGraph.card_graphBall_eq_delannoy _ fun i ↦ by dsimp [L]; omega
  · exact fun h _ _ x ↦ commutingSiteBound_of_sphere_le hF htop hb
      (rectangularTorusGraph.card_sphere_le_lattice x) h

end ManyBody
