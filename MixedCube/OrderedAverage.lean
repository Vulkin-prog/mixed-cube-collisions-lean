module

public import MixedCube.OrderedWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The complete two-axis estimate with the periodic weight kept pointwise -/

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

def saving (p : ℕ) := (p:ℝ)^(-(1/128:ℝ))

theorem saving_pos (p : ℕ) [Fact p.Prime] : 0 < saving p := by
  have hp := (Fact.out : p.Prime).pos
  unfold saving
  positivity

theorem cost_root {V : ℝ} (hh : V^64 ≤ 24/√(p:ℝ)) :
    V ≤ 24*saving p := by
  have hp := (Fact.out : p.Prime).pos
  have hs := saving_pos p
  apply le_of_pow_le_pow_left₀ (show (64:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,saving,← Real.rpow_mul_natCast (by positivity),
    show (-(1/128:ℝ))*(↑(64:ℕ):ℝ) = -(1/2:ℝ) by norm_num,
    Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem test_walk (hf : small f₁) (hg : small f₂) (x : Point) (d : ℕ)
    (u₁ u₂ : Residue p) (A₁ A₂ : Fin 4 → Point) :
    Test (fun i (t : Fin 8 → ZMod p) => order f₁ f₂ i (dot (order A₁ A₂ i)
      (x+displacement d u₁ u₂ A₁ A₂ t))) := by
  refine ⟨fun i _ => order_all (P := fun f : ℤ → ℂ => ∀ z, ‖f z‖ ≤ 1) hf hg i _,?_⟩
  intro i t z
  exact congrArg (order f₁ f₂ i) (walk_missing (x := x) d _ _ t i z)

theorem complete_pair (hd : (d:ZMod p) ≠ 0) (ha : Aligned u₁ u₂ A₁) (hb : Aligned u₂ u₁ A₂)
    (hf : small f₁) (hg : small f₂) (hc : c ≠ 0) (x : Point) (w : Residue d → ℂ) :
    ‖𝔼 t, pairTerm u₁ u₂ A₁ A₂ f₁ f₂ w ZMod.stdAddChar c
      (x+displacement d u₁ u₂ A₁ A₂ t)‖ ≤ ‖w (red d x)‖*(24*saving p) := by
  let W := fun i (t : Fin 8 → ZMod p) => order f₁ f₂ i (dot (order A₁ A₂ i)
      (x+displacement d u₁ u₂ A₁ A₂ t))
  have hw : Test W := test_walk hf hg _ _ _ _ _ _
  have hx := (six_steps hc (project u₁ x) (project u₂ x) W hw).trans triple_mean
  have he (t : Fin 8 → ZMod p) :
      pairTerm u₁ u₂ A₁ A₂ f₁ f₂ w ZMod.stdAddChar c
        (x+displacement d u₁ u₂ A₁ A₂ t) =
      w (red d x)*(phasePanel c (project u₁ x) (project u₂ x) t * ∏ i, W i t) := by
    let h := displacement d u₁ u₂ A₁ A₂ t
    rw [pairTerm,red_add,show red d h = 0 from walk_period _ _ _ _,add_zero,
      project_add,project_add,move₁ hd ha hb,move₂ hd ha hb,phasePanel_eq]
    exact congrArg (fun z => w (red d x)*(kernel ZMod.stdAddChar c
      (project u₁ x+tx t) (project u₂ x+ty t)*z))
        (ordered_product A₁ A₂ f₁ f₂ (fun A f => f (dot A (x+h)))).symm
  simp_rw [he]
  rw [← mul_expect,norm_mul]
  exact mul_le_mul_of_nonneg_left (cost_root hx) (norm_nonneg _)

end
end
end Collisions.Axes
