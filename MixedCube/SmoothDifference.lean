module

public import MixedCube.SmoothPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Forward differences of a real weight at any step -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


def step (σ : α → α) : ℕ → (α → ℂ) → α → ℂ
  | 0, f => f
  | n+1, f => fun x => step σ n f (σ x) - step σ n f x

theorem step_linear (σ : α → α) (n : ℕ) (f g : α → ℂ) (c : ℂ) (x : α) :
    step σ n (fun x => f x + c*g x) x = step σ n f x + c*step σ n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [step,ih]
    ring

theorem step_shift (σ : α → α) (n : ℕ) (f : α → ℂ) (x : α) :
    step σ n (fun y => f (σ y)) x = step σ n f (σ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [step,ih]

theorem step_next (σ : α → α) (n : ℕ) (f : α → ℂ) (x : α) :
    step σ n (fun y => f (σ y) - f y) x = step σ (n+1) f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· - ·) (ih (σ x)) (ih x)

theorem step_real (h : ℝ) (n : ℕ) (he : ∀ x, HasDerivAt Ψ (Φ x) x) (x : ℝ) :
    HasDerivAt (step (· + h) n Ψ) (step (· + h) n Φ x) x := by
  induction n generalizing x with
  | zero => exact he x
  | succ n ih => exact ((ih _).comp_add_const x h).sub (ih x)

theorem step_le (hh : 0 ≤ h) (he : ∀ x, HasDerivAt Ψ (Φ x) x)
    (hu : ∀ x, ‖step (· + h) n Φ x‖ ≤ C) (x : ℝ) : ‖step (· + h) (n+1) Ψ x‖ ≤ C*h := by
  have he' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (step_real h n he z).hasDerivWithinAt)
    (fun z _ => hu z) (convex_univ (𝕜 := ℝ)) (Set.mem_univ x) (Set.mem_univ (x+h))
  simpa only [step,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hh] using he'

end
end
end Collisions.Separate
