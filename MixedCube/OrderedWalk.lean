module

public import MixedCube.OrderedSteps
public import MixedCube.SixSlides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A simultaneous displacement with six initial shifts and two terminal shifts -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {c u v ξ η : ZMod p} {α β : Fin 3 → ZMod p}

variable {A₁ A₂ : Fin 4 → Point} {u₁ u₂ : Residue p} {f₁ f₂ : Fin 4 → ℤ → ℂ}
  {w : Residue d → ℂ} {t : Fin 8 → ZMod p}

def aiming (u₁ u₂ : Residue p) :=
  order (fun _ => u₂) (fun _ => u₁)

def displacement (d : ℕ) (u₁ u₂ : Residue p) (A₁ A₂ : Fin 4 → Point) :=
  walk d (aiming u₁ u₂) (order A₁ A₂)

def tx (t : Fin 8 → ZMod p) :=
  (∑ i, t (front 5 3 i)) + t (back 5 3 (back 2 3 0))

def ty (t : Fin 8 → ZMod p) :=
  (∑ i, t (back 5 3 (front 2 3 i))) + t (back 5 3 (back 2 3 1))

theorem move₁ (hd : (d:ZMod p) ≠ 0) (ha : Aligned u₁ u₂ A₁) (hb : Aligned u₂ u₁ A₂)
    (t : Fin 8 → ZMod p) :
    project u₁ (displacement d u₁ u₂ A₁ A₂ t) = tx t := by
  rw [displacement,walk,project_sum,sum_halves 5 3,sum_halves 2 3,Fin.sum_univ_two]
  simp only [aiming,order,join_front,join_back,stride_move hd (hb _).2,stride_still d _ (ha _).1,
    sum_const_zero,zero_add]
  exact congrArg (_ + ·) ((congrArg₂ (·+·) (stride_move hd (hb 3).2 _)
    (stride_still d _ (ha 3).1 _)).trans (add_zero _))

theorem move₂ (hd : (d:ZMod p) ≠ 0) (ha : Aligned u₁ u₂ A₁) (hb : Aligned u₂ u₁ A₂)
    (t : Fin 8 → ZMod p) :
    project u₂ (displacement d u₁ u₂ A₁ A₂ t) = ty t := by
  rw [displacement,walk,project_sum,sum_halves 5 3,sum_halves 2 3,Fin.sum_univ_two]
  simp only [aiming,order,join_front,join_back,stride_move hd (ha _).2,stride_still d _ (hb _).1,
    sum_const_zero,zero_add]
  exact congrArg (_ + ·) ((congrArg₂ (·+·) (stride_still d _ (hb 3).1 _)
    (stride_move hd (ha 3).2 _)).trans (zero_add _))

theorem phasePanel_eq (c u v : ZMod p) (t : Fin 8 → ZMod p) :
    phasePanel c u v t = kernel ZMod.stdAddChar c (u+tx t) (v+ty t) := by
  simp only [phasePanel,phaseTail,slides,tx,ty,add_assoc]

end
end
end Collisions.Axes
