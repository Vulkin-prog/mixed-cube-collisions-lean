module

public import MixedCube.SmoothDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Bounds of arbitrary order, uniform in height and step size -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


def Regular (Ψ : ℝ → ℂ) (n : ℕ) (C : ℝ) :=
  ∀ (t h : ℝ), 0 ≤ h → ∀ x, ‖step (· + h) n (osc Ψ t) x‖ ≤ C*((1+|t|)*h)^n

theorem Regular.mono (hc : Regular Ψ n C) (hK : C ≤ K) : Regular Ψ n K :=
  fun t h hh x => (hc t h hh x).trans (mul_le_mul_of_nonneg_right hK (by positivity))

theorem Bump.step (hw : Bump Ψ) (ha : Regular (deriv Ψ) n A)
    (hb : Regular (scaled Ψ) n B) : Regular Ψ (n+1) (max A B) := by
  intro t h hh x
  have he : ∀ x, HasDerivAt (osc Ψ t)
      ((fun y => osc (deriv Ψ) t y + t * osc (scaled Ψ) t y) x) x := hw.osc_deriv t
  rw [pow_succ,← mul_assoc,← mul_assoc]
  refine step_le hh he (fun z => ?_) x
  rw [step_linear]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (ha.mono (le_max_left A B) t h hh z)
    (mul_le_mul_of_nonneg_left (hb.mono (le_max_right A B) t h hh z) (abs_nonneg _))).trans_eq ?_
  ring

theorem Bump.order (hw : Bump Ψ) (n : ℕ) : ∃ C, 1 ≤ C ∧ Regular Ψ n C := by
  induction n generalizing Ψ with
  | zero =>
    obtain ⟨C,hC⟩ := hw.compact.exists_bound_of_continuous hw.smooth.continuous
    refine ⟨max C 1,le_max_right ..,fun t h _ x => ?_⟩
    rw [Separate.step,pow_zero,mul_one,osc_norm]
    exact (hC x).trans (le_max_left ..)
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih hw.derivative
    obtain ⟨B,_,hb⟩ := ih hw.rescale
    exact ⟨_,hA.trans (le_max_left _ B),hw.step ha hb⟩

theorem Bump.finite (hw : Bump Ψ) (n : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ j ≤ n, Regular Ψ j C := by
  induction n with
  | zero =>
    obtain ⟨C,hC,h⟩ := hw.order 0
    exact ⟨C,hC,fun j hj => Nat.eq_zero_of_le_zero hj ▸ h⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,_,hb⟩ := hw.order (n+1)
    refine ⟨max A B,hA.trans (le_max_left ..),fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact hb.mono (le_max_right ..)
    exact (ha _ (Nat.le_of_lt_succ hj)).mono (le_max_left ..)

end
end
end Collisions.Separate
