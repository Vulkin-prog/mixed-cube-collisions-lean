module

public import MixedCube.PopularCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Room for every exceptional exponent below half the cover exponent -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Rows Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable {X ε δ γ ρ L : ℝ} {a : ℝ} {W : Finset ℝ}


theorem thin_dense (hx : 0 < X) (hd : Dense X M ε ρ) (γ : ℝ) :
    Dense X M (ε-γ) (ρ/X^γ) := by
  rw [Graph.Dense,Real.rpow_sub hx,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hd (by positivity)

theorem thin_gap (hd : 2*γ < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ M ρ : ℝ, 0 < M → 0 < ρ →
      12*M*(3*ρ^2*M/X^δ) < (ρ/X^γ)^2*M^2/X^((δ-2*γ)/2) := by
  have he : 0 < δ-(γ*2+(δ-2*γ)/2) := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_gt_atTop (36:ℝ))] with x hx h M ρ hm hr
  rw [Real.rpow_sub hx,Real.rpow_add hx,Real.rpow_mul hx.le,Real.rpow_two,
    lt_div_iff₀ (by positivity)] at h
  field_simp
  linarith

theorem light_short (hd : 2*γ < δ) (hg : 0 < γ) (he : γ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge), X = M*N →
      1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Geometry M E →
      ApproxGraph N b f g E →
      (∀ e ∈ E, e.2 ∈ light (Plane.axis (4*M)) (cells X g) (3*ρ^2*M/X^δ)) →
      (E.card:ℝ) ≤ ρ/X^γ*M^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),thin_gap hd,
    theorem_1_1 (sub_pos.mpr he) (show 0 < (δ-2*γ)/2 by linarith)
      (by norm_num : (1:ℝ) ≤ 2)] with X hx hz h M N ρ b f g E heq hm hn hr hu hρ geo ht hs
  have hm' := zero_lt_one.trans_le hm
  have hxp := zero_lt_one.trans_le hx
  let L := 3*ρ^2*M/X^δ
  let S := light (Plane.axis (4*M)) (cells X g) L
  have hb : Box M S := ⟨hm,fun _ hi => Plane.mem_axis.mp (mem_filter.mp hi).1⟩
  have h1 := (div_le_self hr.le (Real.one_le_rpow hx hg.le)).trans hu
  by_contra! hlt
  have hh := h M N (ρ/X^γ) b ⌈X⌉₊ f (cells X g) S E heq hm hn (by positivity) h1
    (thin_dense hxp hρ γ) (ceil_grid hx) geo hlt.le (rounded_test hm' (hm'.trans_le hn)
      heq geo ht) hb (cell_grid hxp) hs
  have hh' : 0 ≤ L := by unfold L; positivity
  exact (hz M ρ hm' hr).not_ge (hh.trans ((light_bound ..).trans
    (mul_le_mul_of_nonneg_right hb.card hh')))

end
end
end Collisions.Labels
