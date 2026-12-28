module

public import MixedCube.CentralSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Room for the two conductor cutoffs and the denominator loss -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Bilinear Central
open FreeNumerator (freeRate primary)

variable {M₀ E : ℝ} {a₁ a₂ : ℕ → ℂ}

namespace Frame
variable (h₀ : Frame ρ Y Z M N Q)
include h₀

theorem merge {s t x y : ℝ} (hx : Cover Y x s) (hy : Cover Y y t) :
    Cover Y (x+y) (1/10^7 + max s t) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_⟩
  rw [Real.rpow_add h₀.pos]
  refine (add_le_add (hx.weaken h₀.one (le_max_left s t)).le
    (hy.weaken h₀.one (le_max_right s t)).le).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (h₀.two.trans h₀.loose.le) (Real.rpow_nonneg h₀.pos.le _)

theorem enough {x t : ℝ} (h : Cover Y x t) (ht : t ≤ 2-1/10000) : x ≤ saved ρ Y :=
  (h.weaken h₀.one (show t ≤ 2-improved ρ by unfold improved;linarith [h₀.season.positive])).le

theorem floor : 1 ≤ low M := Real.one_le_rpow h₀.mone (by norm_num)
theorem cut : Cover Y (low M) (1/2300) :=
  ((h₀.mhi.real (by norm_num : (0:ℝ) ≤ 1/2400) h₀.pos).weaken h₀.one (by norm_num))

theorem bottom : Y^(1/2500:ℝ) ≤ low M :=
  (Real.rpow_le_rpow_of_exponent_le h₀.one
    (show (1:ℝ)/2500 ≤ (1-1/7000)*(1/2400) by norm_num)).trans
      (below_power h₀.mmin (by norm_num) h₀.pos)

theorem top : 1 ≤ high Y := Real.one_le_rpow h₀.one (by norm_num)
theorem above : low M ≤ high Y := (h₀.cut.weaken h₀.one (by norm_num : (1:ℝ)/2300 ≤ 1/32)).le

theorem admissible : high Y * low M ≤ M ∧ high Y * low M ≤ N := by
  have hh := (((same h₀.pos (1/32)).mul h₀.cut h₀.pos).weaken h₀.one
    (show (1:ℝ)/32+1/2300 ≤ 1-1/7000 by norm_num)).le
  exact ⟨hh.trans h₀.mmin,hh.trans h₀.nlo⟩

theorem free_bound : Free Q N (high Y) Z := by
  refine h₀.free h₀.qone h₀.none (zero_lt_one.trans_le h₀.top) ?_
  rw [← Real.rpow_natCast Y 4]
  exact ((((h₀.constant (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul h₀.qhi h₀.pos).mul
    h₀.nhi h₀.pos).weaken h₀.one (by norm_num)).le

theorem rate : Cover Y (freeRate Q N (high Y)) (-(12/1000)) := by
  have he {t x : ℝ} (hy : Y^t ≤ x) {u : ℝ} (hu : 0 ≤ u) : Cover Y (x^(-u)) (-(t*u)) := by
    have hh := (same h₀.pos 0).div (below_power hy hu h₀.pos) h₀.pos
    rw [Real.rpow_zero,one_div,← Real.rpow_neg (by
      exact (le_trans (Real.rpow_nonneg h₀.pos.le _) hy)),zero_sub] at hh
    exact hh
  have h₁ := (he h₀.qlo (by norm_num : (0:ℝ) ≤ 1/80)).mul
    ((h₀.qhi.div h₀.nlo h₀.pos).real (by norm_num : (0:ℝ) ≤ 1/5) h₀.pos) h₀.pos
  have h₂ := he h₀.nlo (by norm_num : (0:ℝ) ≤ 1/34)
  have h₃ := he (le_refl (Y^(1/32:ℝ))) (by norm_num : (0:ℝ) ≤ 1/2)
  exact (h₀.merge (h₀.merge h₁ h₂) h₃).weaken h₀.one (by norm_num)
end Frame

end
end
end Collisions.Projection
