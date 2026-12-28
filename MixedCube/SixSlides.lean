module

public import MixedCube.EchoCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Three differences on each axis, keeping the last two functions -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {c u v ξ η : ZMod p} {α β : Fin 3 → ZMod p}

def phaseTail (c x v : ZMod p) :=
  slides 3 (fun y (t : Fin 2 → ZMod p) => kernel ZMod.stdAddChar c (x+t 0) (y+t 1)) v

def phasePanel (c u v : ZMod p) := slides 3 (fun x => phaseTail c x v) u

def afterFirst (c : ZMod p) (α : Fin 3 → ZMod p) (x y : ZMod p)
    (t : Fin 2 → ZMod p) :=
  differenced (kernel ZMod.stdAddChar c) α (x+t 0) (y+t 1)

theorem stripe_first (c v : ZMod p) (α : Fin 3 → ZMod p) (x : ZMod p) :
    stripe (fun x => phaseTail c x v) α x = slides 3 (afterFirst c α x) v := by
  funext t
  simp only [stripe,phaseTail,slides,afterFirst,differenced,mixedCubeProduct]
  refine prod_congr rfl fun ω _ => ?_
  rw [add_right_comm x]

theorem stripe_last (c : ZMod p) (α β : Fin 3 → ZMod p) (x y : ZMod p) :
    stripe (afterFirst c α x) β y = residual c α β x y := by
  funext t
  simp only [stripe,afterFirst,residual,echo,mixedCubeProduct]
  refine prod_congr rfl fun ω _ => ?_
  rw [add_right_comm y]

def triplePrice (α β : Fin 3 → ZMod p) :=
  8/√(p:ℝ) + collisions α + collisions β

theorem six_steps (hc : c ≠ 0) (u v : ZMod p) :
    Capped 6 (phasePanel c u v) (𝔼 α, 𝔼 β, triplePrice (p := p) α β) := by
  refine peel 3 3 (fun x => phaseTail c x v) u _ ?_
  intro α x
  rw [stripe_first]
  refine peel 0 3 (afterFirst c α x) v _ ?_
  intro β y
  rw [stripe_last]
  exact echo_all hc _ _ _ _

theorem triple_mean :
    (𝔼 α, 𝔼 β, triplePrice (p := p) α β) ≤ 24/√(p:ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  have hm : √(p:ℝ) ≤ p := by
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ (by exact_mod_cast hp) (by decide)
  have ht := (weight_mean (p := p)).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) hm)
  simp only [triplePrice,expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (add_le_add le_rfl ht) ht).trans_eq (by ring)

end
end
end Collisions.Axes
