module

public import MixedCube.SurvivingSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two blocks of differences give an exact product phase -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {c u v ξ η : ZMod p} {α β : Fin 3 → ZMod p}

def echo (c : ZMod p) (α β : Fin 3 → ZMod p) (u v : ZMod p) : ℂ :=
  mixedCubeProduct (fun _ => differenced (kernel ZMod.stdAddChar c) α u) β v

theorem echo_regular (hu : Regular α u) (hv : Regular β v) (c : ZMod p) :
    echo c α β u v = ZMod.stdAddChar (c*(alternating α u * alternating β v)) := by
  rw [echo,no_horizontal_pole _ _ _ _ hu,cube_signal _ _ _ _ hv,alternating,alternating,
    mul_assoc]

theorem echo_zero₁ (hu : ¬ Regular α u) (c v : ZMod p) (β : Fin 3 → ZMod p) :
    echo c α β u v = 0 := by
  rw [echo,at_horizontal_pole _ _ _ _ hu,mixedCubeProduct]
  exact prod_eq_zero (mem_univ (fun _ => false)) (by simp)

theorem echo_zero₂ (hv : ¬ Regular β v) (c u : ZMod p) (α : Fin 3 → ZMod p) :
    echo c α β u v = 0 := by
  by_cases hu : Regular α u
  · unfold Regular at hv
    push Not at hv
    obtain ⟨ω,hω⟩ := hv
    rw [echo,no_horizontal_pole _ _ _ _ hu,mixedCubeProduct]
    exact prod_eq_zero (mem_univ ω) (by simp [spike,hω])
  exact echo_zero₁ hu _ _ _

theorem echo_bound (c : ZMod p) (α β : Fin 3 → ZMod p) (u v : ZMod p) :
    ‖echo c α β u v‖ ≤ 1 := by
  by_cases hu : Regular α u
  · by_cases hv : Regular β v
    · simp [echo_regular hu hv,AddChar.norm_apply]
    simp [echo_zero₂ hv]
  simp [echo_zero₁ hu]

theorem echo_sum_on (c u v : ZMod p) (α β : Fin 3 → ZMod p) (f g : ZMod p → ℂ) :
    (∑ x, ∑ y, f x*g y*echo c α β (u+x) (v+y)) =
    ∑ x ∈ safeSet α u, ∑ y ∈ safeSet β v, f x*g y*
      ZMod.stdAddChar (c*(alternating α (u+x) * alternating β (v+y))) := by
  unfold safeSet
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Regular α (u+x)
  · rw [ite_eq_left hx,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split
    next hy => rw [echo_regular hx hy]
    next hy => rw [echo_zero₂ hy,mul_zero]
  · simp [hx,echo_zero₁ hx]

end
end
end Collisions.Axes
