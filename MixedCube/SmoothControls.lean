module

public import MixedCube.DifferenceProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Uniform cyclic control for both orientations of each Mellin term -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


theorem power_norm (j : ℕ) (z : ℂ) : ‖conjugationPower j z‖ = ‖z‖ := by
  induction j with
  | zero => rfl
  | succ j ih => exact (norm_star _).trans ih

theorem step_oriented (σ : α → α) (j n : ℕ) (f : α → ℂ) (z : α) :
    step σ n (fun a => conjugationPower j (f a)) z = conjugationPower j (step σ n f z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [step,ih,map_sub]

theorem Control.oriented (hf : Control σ n C δ f) (j : ℕ) :
    Control σ n C δ (fun a => conjugationPower j (f a)) := by
  intro k hk z
  rw [step_oriented,power_norm]
  exact hf k hk z

theorem Control.pull {z : β → α} {τ : β → β} (hf : Control σ n C δ f)
    (hz : ∀ a, z (τ a) = σ (z a)) : Control τ n C δ (fun a => f (z a)) := by
  have he (j : ℕ) (a : β) : step τ j (fun a => f (z a)) a = step σ j f (z a) := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih => simp only [step,ih,hz]
  exact fun j hj a => (congrArg norm (he j a)).trans_le (hf j hj _)

theorem Control.fixed (hf : Control σ n C δ f) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    Control id n C δ f := by
  intro k hk x
  cases k with
  | zero => exact hf 0 hk x
  | succ k =>
    rw [← step_next,step_zero (fun _ _ => sub_self _),norm_zero]
    positivity

structure Sample (X C δ : ℝ) (n : ℕ) (F : ZMod p → ℂ) : Prop where
  control : Control (· + 1) n C δ F
  support : ∀ z, F z ≠ 0 → X/2 ≤ z.val ∧ (z.val:ℝ) ≤ 5*X

theorem Sample.oriented (hf : Sample X C δ n F) (j : ℕ) :
    Sample X C δ n (fun z => conjugationPower j (F z)) :=
  ⟨hf.control.oriented j,fun z hz => hf.support z fun he => hz (by rw [he,map_zero])⟩

theorem Sample.simple (hf : Sample X C δ n F) (x : ZMod p) : ‖F x‖ ≤ C := by
  simpa only [step,pow_zero,mul_one] using hf.control 0 (Nat.zero_le _) x

theorem Bump.sample [NeZero p] (hw : Bump Ψ) (hx : 0 < X) (hp : 5*X < p)
    (hn : (n:ℝ) < X/2) (hc : 0 ≤ C) (he : ∀ j ≤ n, Regular Ψ j C)
    (ht : 1+|t| ≤ T) : Sample X C (T/X) n (archTerm p X Ψ t) := by
  constructor
  · intro j hj x
    have hu : ∀ k ≤ j, archTerm p X Ψ t ((· + 1)^[k] x) =
        additive (t*log X)*osc Ψ t ((· + 1/X)^[k] (x.val/X:ℝ)) := by
      intro k hk
      have hk' : (k:ℝ) < X/2 := lt_of_le_of_lt (by exact_mod_cast hk.trans hj) hn
      simp only [add_right_iterate,nsmul_eq_mul,mul_one]
      rw [sample_periodic hw hx hp hk',Nat.cast_add,add_div,mul_one_div]
    rw [step_along hu,norm_mul,additive_norm,one_mul]
    exact (he j hj t _ (by positivity) _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by rw [mul_one_div];gcongr) _) hc)
  intro z hz
  have hz' := hw.support (z.val/X) fun he => hz (by rw [archTerm,he,zero_mul])
  exact ⟨by linarith [(le_div_iff₀ hx).mp hz'.1],(div_le_iff₀ hx).mp hz'.2⟩

end
end
end Collisions.Separate
