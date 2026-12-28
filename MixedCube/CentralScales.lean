module

public import MixedCube.CyclicSplit
public import KloostermanComplements.CentralTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One common subpower budget for the entire trilinear argument -/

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

def loss (ρ : ℝ) : ℝ := room ρ / 100

def low (M : ℝ) := M^(1/2400:ℝ)
def high (Y : ℝ) := Y^(1/32:ℝ)
def saved (ρ Y : ℝ) := Y^(2-improved ρ)

theorem loss_pos (hr : ρ < 1/2) : 0 < loss ρ := by unfold loss;linarith [room_pos hr]
theorem loss_small (hp : 0 < ρ) : loss ρ ≤ 1/10^7 := by unfold loss room;linarith

structure Ready (ρ Y Z : ℝ) : Prop where
  season : Season ρ Y
  exact : Z = Y^loss ρ
  logs : Logs (Y^4) Z
  divisor : ∀ i : ℕ, (i:ℝ) ≤ Y^4 → tau i ≤ Z
  split : ∀ M : ℝ, Y^(1/2:ℝ) ≤ M → M ≤ Y^2 → Approximation M (M^(loss ρ/2))
  free : ∀ {Q N D}, 1 ≤ Q → 1 ≤ N → 0 < D → 2*Q*N ≤ Y^4 → Free Q N D Z

theorem ready (hp : 0 < ρ) (hr : ρ < 1/2) :
    ∀ᶠ Y : ℝ in atTop, Ready ρ Y (Y^loss ρ) := by
  have he := loss_pos hr
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 (approximation_eventually (by positivity : 0 < loss ρ/2))
  have ha := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (eventually_ge_atTop M₀)
  filter_upwards [season_eventually hp hr,budget_eventually he,ha,free_eventually he,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2^20:ℝ)),
    Graph.log_cost (by positivity : 0 < loss ρ/2) 1,
    eventually_rpow_dominates 128 (show loss ρ/2 < loss ρ by linarith)]
    with Y hs hd hh hf hL h₁ h₂
  have hy := hs.pos
  refine ⟨hs,rfl,⟨one_le_pow₀ hs.one,hL,?_⟩,
    fun i hi => hd.tau i (hi.trans (pow_le_pow_right₀ hs.one (by decide))),
    fun M hM _ => hM₀ M (hh.trans hM),hf⟩
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

namespace Ready
variable (h₀ : Ready ρ Y Z)
include h₀

theorem one : 1 ≤ Y := h₀.season.one
theorem pos : 0 < Y := h₀.season.pos
theorem zp : 0 < Z := h₀.logs.pos
theorem big : 10^6 ≤ Z := (by norm_num : (10:ℝ)^6 ≤ 2^20).trans h₀.logs.big
theorem two : 2 ≤ Z := by linarith [h₀.big]
theorem budget : Cover Y Z (loss ρ) := ⟨h₀.zp.le,h₀.exact.le⟩
theorem loose : Cover Y Z (1/10^7) := h₀.budget.weaken h₀.one (loss_small h₀.season.positive)
theorem price : 1 ≤ saved ρ Y := Real.one_le_rpow h₀.one
  (by unfold improved;linarith [h₀.season.positive])
theorem reserve : 2*Z ≤ Y^room ρ := by
  refine (mul_le_mul_of_nonneg_right h₀.two h₀.zp.le).trans ?_
  exact ((h₀.budget.mul h₀.budget h₀.pos).weaken h₀.one (by unfold loss;linarith [room_pos h₀.season.upper])).le

end Ready

end
end
end Collisions.Projection
