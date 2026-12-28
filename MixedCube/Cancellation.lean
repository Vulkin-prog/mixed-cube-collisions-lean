module

public import MixedCube.SmoothControls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Repeated summation by parts on a finite permutation with boundary zeros -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {c : ℂ} {e : Equiv.Perm α}


def Transition (e : Equiv.Perm α) (n : ℕ) (f g : α → ℂ) (c : ℂ) :=
  ∀ a, g (e a) ≠ c*g a → ∀ k ≤ n, f (e^[k] (e a)) = 0

theorem Transition.next (hu : Transition e (n+1) f g c) :
    Transition e n (fun a => f (e a) - f a) g c := by
  intro a ha k hk
  have hh := hu a ha (k+1) (Nat.succ_le_succ hk)
  rw [Function.iterate_succ_apply'] at hh
  exact sub_eq_zero.mpr (hh.trans (hu a ha k (Nat.le_succ_of_le hk)).symm)

variable [Fintype α]

theorem Transition.shift (hu : Transition e n f g c) :
    c * (𝔼 a, f (e a)*g a) = 𝔼 a, f a*g a := by
  rw [mul_expect]
  refine Fintype.expect_equiv e _ _ fun a => ?_
  by_cases hh : g (e a) = c*g a
  · rw [hh];ring
  have he : f (e a) = 0 := hu a hh 0 (Nat.zero_le _)
  rw [he,zero_mul,zero_mul,mul_zero]

theorem Transition.single (hu : Transition e n f g c) (hc : ‖c‖ = 1) :
    ‖1-c‖ * ‖𝔼 a, f a*g a‖ = ‖𝔼 a, (f (e a)-f a)*g a‖ := by
  simp only [sub_mul,expect_sub_distrib]
  rw [← norm_mul,sub_mul,one_mul]
  conv_rhs => rw [← one_mul ‖_‖,← hc,← norm_mul,mul_sub,hu.shift]

theorem Transition.all (hu : Transition e n f g c) (hc : ‖c‖ = 1) :
    ‖1-c‖^n * ‖𝔼 a, f a*g a‖ = ‖𝔼 a, step e n f a*g a‖ := by
  induction n generalizing f with
  | zero => rw [pow_zero,one_mul,step]
  | succ n ih =>
    rw [pow_succ,mul_assoc,hu.single hc,ih hu.next]
    simp only [step_next]

theorem cancellation [Nonempty α] (hu : Transition e n f g c) (hc : ‖c‖ = 1)
    (hg : ∀ a, ‖g a‖ = 1) (hD : 0 ≤ D) (he : 1 ≤ D*‖1-c‖)
    (hf : Control e n C δ f) : ‖𝔼 a, f a*g a‖ ≤ C*(D*δ)^n := by
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := n) he)).trans ?_
  rw [mul_pow,mul_assoc,hu.all hc,mul_pow,mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ((RCLike.norm_expect_le (K := ℂ)).trans ?_) (by positivity)
  refine (expect_le_expect (g := fun _ => C*δ^n) fun a _ => ?_).trans_eq (Fintype.expect_const _)
  rw [norm_mul,hg,mul_one]
  exact hf n le_rfl _

end
end
end Collisions.Separate
