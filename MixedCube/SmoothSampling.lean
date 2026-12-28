module

public import MixedCube.SmoothPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Transporting bounded-order differences to cyclic samples across the endpoint -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


theorem step_along {σ : α → α} {τ : β → β} {f : α → ℂ} {g : β → ℂ} {a : α} {b : β}
    {c : ℂ} (h : ∀ j ≤ n, f (σ^[j] a) = c * g (τ^[j] b)) :
    step σ n f a = c * step τ n g b := by
  induction n generalizing a b with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have he (j : ℕ) (hj : j ≤ n) : f (σ^[j] (σ a)) = c * g (τ^[j] (τ b)) := by
      simpa only [Function.iterate_succ_apply] using h (j+1) (Nat.succ_le_succ hj)
    rw [step,step]
    exact (congrArg₂ (· - ·) (ih he) (ih fun j hj => h j (Nat.le_succ_of_le hj))).trans
      (mul_sub ..).symm

theorem step_zero {a : α} (h : ∀ j ≤ n, f (σ^[j] a) = 0) : step σ n f a = 0 := by
  induction n generalizing a with
  | zero => exact h _ le_rfl
  | succ n ih =>
    have he (j : ℕ) (hj : j ≤ n) : f (σ^[j] (σ a)) = 0 := by
      simpa only [Function.iterate_succ_apply] using h (j+1) (Nat.succ_le_succ hj)
    exact (congrArg₂ (· - ·) (ih he) (ih fun j hj => h j (Nat.le_succ_of_le hj))).trans
      (sub_self _)

variable [NeZero p]

theorem val_shift_one (x : ZMod p) (j : ℕ) :
    (x+j).val = (x.val+j)%p := by
  rw [← ZMod.val_natCast, Nat.cast_add,ZMod.natCast_zmod_val]

theorem sample_periodic (hw : Bump Ψ) (hx : 0 < X) (hp : 5*X < p)
    (hj : (j:ℝ) < X/2) (t : ℝ) (x : ZMod p) :
    archTerm p X Ψ t (x+j) = additive (t*log X)*osc Ψ t (((x.val+j:ℕ):ℝ)/X) := by
  let k := x.val+j
  rw [archTerm,val_shift_one,osc]
  change Ψ (((k%p:ℕ):ℝ)/X)*_ = _* (Ψ ((k:ℝ)/X)*_)
  rcases lt_or_ge k p with h|h
  · rw [Nat.mod_eq_of_lt h]
    by_cases hk : k = 0
    · have he : Ψ (0/X) = 0 := by
        exact not_ne_iff.mp fun hz => (by norm_num : (0:ℝ)/X ∉ Set.Icc (1/2:ℝ) 5) (hw.support _ hz)
      simp [show x.val+j = 0 from hk,hk,zero_div] at he ⊢
      simp [he]
    change Ψ ((k:ℝ)/X)*additive (t*log k) =
      _ * (Ψ ((k:ℝ)/X) * additive (t*log ((k:ℝ)/X)))
    rw [mul_left_comm,← additive_add,Real.log_div (by positivity) hx.ne',
      ← mul_add,add_sub_cancel]
  have hk : (p:ℝ) ≤ k := by exact_mod_cast h
  have he : (k%p:ℕ) ≤ j := by
    rw [Nat.mod_eq_sub_mod h]
    exact (Nat.mod_le ..).trans (by unfold k;have := x.val_lt;omega)
  have he' : ((k%p:ℕ):ℝ) ≤ j := by exact_mod_cast he
  have hz : Ψ (((k%p:ℕ):ℝ)/X) = 0 := not_ne_iff.mp fun hn => by
    linarith [(le_div_iff₀ hx).mp (hw.support _ hn).1]
  have hz' : Ψ ((k:ℝ)/X) = 0 := not_ne_iff.mp fun hn => by
    linarith [(div_le_iff₀ hx).mp (hw.support _ hn).2]
  rw [hz,hz',zero_mul,zero_mul,mul_zero]

end
end
end Collisions.Separate
