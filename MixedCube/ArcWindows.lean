module

public import MixedCube.ArcPrices
public import MixedCube.ScaleLimit
public import MixedCube.GridParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The positive window and the larger signed window -/

namespace Collisions.Packing
open Finset Real Filter Complements.Rows Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable {w : Layout} {e : Edge} {o : ℤ}

theorem exact_at (he : e ∈ w.edges o) :
    Same (((e.2:ℝ)-e.1)*(w.g o e.2-w.f o e.1)) 0 := by
  obtain ⟨k,hk⟩ := constraint he
  rw [abs_nonpos_iff,sub_eq_zero] at hk
  exact ⟨k,by rw [sub_zero,hk]⟩

theorem gaps (he : e ∈ w.edges o) :
    w.M < (e.2:ℝ)-e.1 ∧ (e.2:ℝ)-e.1 ≤ 2*w.M := by
  obtain ⟨_,_,_,_,h1,h2⟩ := loc he
  rw [M,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  exact_mod_cast And.intro h1 h2

theorem positive_window (hn : w.n = 1) (he : e ∈ w.edges 1) :
    1 ≤ e.1 ∧ (e.1:ℝ) ≤ w.M ∧ 1 ≤ e.2 ∧ (e.2:ℝ) ≤ 4*w.M := by
  obtain ⟨h1,h2,h3,h4,_⟩ := loc he
  rw [width,hn] at h2 h4
  have t : e.1 ≤ 2*(w.H:ℤ) ∧ e.2 ≤ 4*(2*(w.H:ℤ)) := by omega
  exact ⟨h1,by unfold M;exact_mod_cast t.1,by omega,by unfold M; exact_mod_cast t.2⟩

def origin (w : Layout) : ℤ := -8*w.H

theorem signed_window (hn : w.n = 12) : Geometry w.M (w.edges w.origin) := by
  have aux : ∀ a ∈ w.edges w.origin, |(a.1:ℝ)| ≤ 4*w.M ∧ |(a.2:ℝ)| ≤ 4*w.M := by
    intro a ha
    obtain ⟨h1,h2,h3,h4,_⟩ := loc ha
    simp only [origin,width,hn] at h1 h2 h3 h4
    have hu : |a.1| ≤ 4*(2*(w.H:ℤ)) ∧ |a.2| ≤ 4*(2*(w.H:ℤ)) := by
      rw [abs_le,abs_le]
      omega
    unfold M
    exact_mod_cast hu
  exact ⟨fun a ha => (aux a ha).1,fun a ha => (aux a ha).2,fun _ ha => gaps ha⟩

end Layout

variable {X ε γ δ u C : ℝ} {w : Layout}

theorem choose_scale (hu : 0 < u) (hv : u < 1/20) (he : ε < 1/20)
    (n : ℕ) (hn : n ≤ 12) :
    ∀ᶠ X : ℝ in atTop, ∃ (w : Layout) (N : ℝ),
      w.n = n ∧ Scaled w X u ∧ X = w.M*N ∧ w.M ≤ N ∧ (w.denom:ℝ) < X ∧
        ∀ ρ : ℝ, 1/17 ≤ ρ → Dense X w.M ε ρ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually (eventually_gt_atTop 4000),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop 17)]
    with X hx h1 h2
  obtain ⟨w,hn,hs⟩ := realize hx hu n hn
  obtain ⟨hm,hd⟩ := size_at hs hv.le h1
  have hp := zero_lt_one.trans_le w.unit
  exact ⟨w,X/w.M,hn,hs,(mul_div_cancel₀ _ hp.ne').symm,(le_div_iff₀ hp).mpr hm,
    hd,fun _ h => (density_at hs h2).trans h⟩

end
end
end Collisions.Packing
