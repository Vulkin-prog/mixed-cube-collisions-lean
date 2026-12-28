module

public import MixedCube.RawFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform scales and numerical margins for Proposition 6.2 -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

/-- The subpower budget within the bilinear argument. -/
def room (ρ : ℝ) : ℝ := (1-2*ρ)/10^11

def beta (ρ : ℝ) : ℝ := (1-2*ρ)/300000

def improved (ρ : ℝ) : ℝ := (1-2*ρ)/240000

def radius (ρ : ℝ) : ℝ := ρ/4800

def below (ρ : ℝ) : ℝ := (1-2*ρ)/460800

def cap (ρ : ℝ) : ℝ := (1-2*ρ)/115200

theorem room_pos (hr : ρ < 1/2) : 0 < room ρ := by unfold room;linarith
theorem beta_pos (hr : ρ < 1/2) : 0 < beta ρ := by unfold beta;linarith
theorem improves (hr : ρ < 1/2) : beta ρ < improved ρ := by unfold beta improved;linarith

structure Season (ρ Y : ℝ) : Prop where
  positive : 0 < ρ
  upper : ρ < 1/2
  large : 10^18 ≤ Y^room ρ
  reserve : Determinant.Reserve (Y^(1/4800:ℝ)) Y ((Y^room ρ)^10)
  budget : Budget Y (Y^room ρ)
  extra : Budget (Y^2) (Y^room ρ)
  log : 1000000*(1+Real.log Y) ≤ Y^room ρ
  hyperbola : Second.Ready (Y^(1/4800:ℝ))

theorem season_eventually (hp : 0 < ρ) (hr : ρ < 1/2) : ∀ᶠ Y in atTop, Season ρ Y := by
  have hd := room_pos hr
  have hh : Tendsto (fun Y : ℝ => Y^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hl := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4800)
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop hd).eventually
    (eventually_ge_atTop (10^18:ℝ)),hl.eventually
    (Determinant.reserve_eventually (by positivity : 0 < 48000*room ρ)),budget_eventually hd,
    hh.eventually (budget_eventually (by positivity : 0 < room ρ/2)),
    Graph.log_cost (by positivity : 0 < room ρ/2) 1,
    eventually_rpow_dominates 1000000 (show room ρ/2 < room ρ by linarith),
    hl.eventually Second.ready_eventually] with Y hy hx hv hb he hg hg' hh'
  refine ⟨hp,hr,hx,?_,hb,?_,(mul_le_mul_of_nonneg_left hg (by norm_num)).trans hg',hh'⟩
  · rw [← Real.rpow_mul_natCast hy.le,show 1/4800*((4800:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one,← Real.rpow_mul hy.le,show 1/4800*(48000*room ρ) = room ρ*((10:ℕ):ℝ)
        by norm_num;ring,Real.rpow_mul_natCast hy.le] at hv
    exact hv
  rw [← Real.rpow_natCast_mul hy.le,show ((2:ℕ):ℝ)*(room ρ/2) = room ρ by norm_num;ring] at he
  exact he

namespace Season
variable (h : Season ρ Y)
include h

theorem one : 1 ≤ Y := h.budget.scale
theorem pos : 0 < Y := zero_lt_one.trans_le h.one
theorem spare : (Y^room ρ)^100000 ≤ Y^cap ρ := by
  rw [← Real.rpow_mul_natCast h.pos.le]
  apply Real.rpow_le_rpow_of_exponent_le h.one
  unfold cap room
  norm_num
  linarith [h.upper]

theorem scale : (Y^radius ρ)^2*(Y^cap ρ)^24 = Y^(1/4800:ℝ) := by
  rw [← Real.rpow_mul_natCast h.pos.le,← Real.rpow_mul_natCast h.pos.le,← Real.rpow_add h.pos]
  unfold radius cap
  congr 1
  norm_num
  ring

theorem rate : (Y^room ρ)^14*Y^4/Y^cap ρ ≤ (Y^(2-improved ρ))^2 := by
  rw [← Real.rpow_mul_natCast h.pos.le,← Real.rpow_mul_natCast h.pos.le,
    ← Real.rpow_natCast Y 4,← Real.rpow_add h.pos,← Real.rpow_sub h.pos]
  apply Real.rpow_le_rpow_of_exponent_le h.one
  unfold room cap improved
  norm_num
  linarith [h.upper]

end Season

end
end
end Collisions.Bilinear
