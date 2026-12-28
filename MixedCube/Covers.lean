module

public import MixedCube.CellThreshold
public import MixedCube.FlipGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Corollary 1.2 with a variable saving for exceptional edges -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Rows Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable {X ε δ γ ρ L : ℝ} {a : ℝ} {W : Finset ℝ}


def DoubleCover (X M ρ δ γ : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) :=
  ∃ L R : Finset ℝ, (L.card:ℝ) ≤ 4*X^δ/ρ^2 ∧ (R.card:ℝ) ≤ 4*X^δ/ρ^2 ∧
    ((E.filter fun e => ¬ (Covered X L (f e.1) ∧ Covered X R (g e.2))).card:ℝ) ≤
      2*(ρ/X^γ*M^2)

theorem one_side (hd : 2*γ < δ) (hg : 0 < γ) (he : γ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E → ∃ R : Finset ℝ, (R.card:ℝ) ≤ 4*X^δ/ρ^2 ∧
      ((E.filter fun e => ¬ Covered X R (g e.2)).card:ℝ) ≤ ρ/X^γ*M^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),light_short hd hg he] with
    X hx h M N ρ b f g E heq hm hn hr hu hρ geo ht
  let R := heavy (Plane.axis (4*M)) (cells X g) (3*ρ^2*M/X^δ)
  refine ⟨R,heavy_card hm hx hr δ _,h M N ρ b f g _ heq hm hn hr hu hρ
    (geo.sub (filter_subset _ _)) (fun e he => ht e (mem_filter.mp he).1) ?_⟩
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨Plane.mem_axis.mpr (geo.right _ h1),fun hw => h2 (cell_covers hx hw)⟩

/-- The two covers have the stated number and length of arcs. Every
positive γ below both ε and δ/2 is allowed. -/
theorem covers (hd : 2*γ < δ) (hg : 0 < γ) (he : γ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E → DoubleCover X M ρ δ γ f g E := by
  filter_upwards [one_side hd hg he] with X h M N ρ b f g E heq hm hn hr hu hρ geo ht
  obtain ⟨R,hR,hr'⟩ := h M N ρ b f g E heq hm hn hr hu hρ geo ht
  obtain ⟨A,hA,hf⟩ := h M N ρ b _ _ _ heq hm hn hr hu hρ (flip_geometry geo) (flip_test ht)
  let L := A.image Neg.neg
  refine ⟨L,R,(Nat.cast_le.mpr card_image_le).trans hA,hR,?_⟩
  have hl := (Nat.cast_le.mpr (flip_card E X f A)).trans hf
  rw [two_mul]
  refine le_trans (count_rest ?_) (add_le_add hl hr')
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  by_cases hx : Covered X L (f e.1)
  · exact Or.inr (mem_filter.mpr ⟨h1,fun hy => h2 ⟨hx,hy⟩⟩)
  · exact Or.inl (mem_filter.mpr ⟨h1,hx⟩)

/-- The published saving, with exceptional-edge constant 2. -/
theorem corollary_1_2 (hd : 0 < δ) (he : δ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E → DoubleCover X M ρ δ (δ/4) f g E :=
  covers (by linarith) (by linarith) (by linarith)

end
end
end Collisions.Labels
