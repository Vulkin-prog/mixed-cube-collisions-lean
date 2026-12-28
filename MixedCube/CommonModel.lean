module

public import MixedCube.ShortPoint
public import KloostermanComplements.ModelWindows
public import KloostermanComplements.NaturalProduct
public import KloostermanComplements.ConvolutionSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Choosing a common cyclic model and two explicit smooth cutoffs -/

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

open FourierModel Central

def plateau (x : ℝ) := transition (2+2*x) (2-2*x)

theorem plateau_range {t : ℝ} (h : plateau t ≠ 0) : |t| ≤ 1 := by
  obtain ⟨hl,hr⟩ := transition_support h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tests : Arc.Windows plateau apron := by
  have hh : Arc.plateau plateau := by
    intro t ht
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    exact transition_one (by linarith) (by linarith)
  refine ⟨⟨?_,?_,hh 0 (by norm_num),fun _ h => plateau_range h, windows.compact_cut,
    windows.smooth_cut,windows.range,windows.plateau⟩,hh,apron_smooth⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
      fun _ h => abs_le.mp (plateau_range h)
  exact transition_smooth (contDiff_const.add (contDiff_const.mul contDiff_id))
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

def modelDepth (M : ℝ) := M^(1/60:ℝ)

structure Split (p : ℕ) [NeZero p] (M U V E : ℝ) (u v : ℕ → ℂ)
    (F H : ZMod p → ℂ) : Prop where
  lower : 4000*M ≤ p
  upper : (p:ℝ) ≤ 8000*M
  agree : ∀ i ∈ sourceBand M, productSeq U V u v i = sampled F i + sampled H i
  tail : ∀ i, ‖F i‖ ≤ 2*E
  small : gowersNorm 3 F ≤ E/M^(1/480:ℝ)
  point : ∀ i, ‖H i‖ ≤ E
  mass : Separate.cost H ≤ E*M^(1/120:ℝ)

def Approximation (M E : ℝ) :=
  ∀ {U V : ℝ} {u v : ℕ → ℂ}, U*V = M → M^(2/15:ℝ) ≤ U → U ≤ V →
    (∀ i ∈ box U, ‖u i‖ ≤ 1) → (∀ i ∈ box V, ‖v i‖ ≤ 1) →
    ∃ (p : ℕ) (_ : Fact p.Prime) (F H : ZMod p → ℂ), Split p M U V E u v F H

theorem depth (hm : 1 ≤ M) :
    1 ≤ modelDepth M ∧ modelDepth M ≤ M^Cube.sigmaStar (2/15) ∧
    Mass.eighth (modelDepth M) = M^(1/480:ℝ) ∧ √(modelDepth M) = M^(1/120:ℝ) := by
  have hp := zero_lt_one.trans_le hm
  refine ⟨Real.one_le_rpow hm (by norm_num),?_,?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hm (by unfold Cube.sigmaStar;norm_num)
  · unfold Mass.eighth modelDepth
    rw [← Real.rpow_mul hp.le]
    norm_num
  rw [Real.sqrt_eq_rpow,modelDepth,← Real.rpow_mul hp.le]
  norm_num

end
end
end Collisions.Projection
