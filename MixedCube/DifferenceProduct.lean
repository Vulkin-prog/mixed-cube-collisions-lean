module

public import MixedCube.SmoothSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A discrete product rule for any finite collection of samples -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


def Control (σ : α → α) (n : ℕ) (C δ : ℝ) (f : α → ℂ) :=
  ∀ j ≤ n, ∀ x, ‖step σ j f x‖ ≤ C*δ^j

theorem Control.mono (hc : Control σ n C δ f) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (he : δ ≤ E) : Control σ n C E f := fun j hj x =>
  (hc j hj x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ he _) hC)

theorem Control.lower (hc : Control σ (n+1) C δ f) : Control σ n C δ f :=
  fun j hj => hc j (Nat.le_succ_of_le hj)

theorem Control.shift (hc : Control σ n C δ f) : Control σ n C δ (fun x => f (σ x)) :=
  fun j hj x => by rw [step_shift]; exact hc j hj _

theorem Control.diff (hc : Control σ (n+1) C δ f) :
    Control σ n (C*δ) δ (fun x => f (σ x)-f x) := by
  intro j hj x
  rw [step_next,mul_assoc,← pow_succ']
  exact hc _ (Nat.succ_le_succ hj) _

theorem step_add (σ : α → α) (n : ℕ) (f g : α → ℂ) (x : α) :
    step σ n (fun x => f x + g x) x = step σ n f x + step σ n g x := by
  simpa only [one_mul] using step_linear σ n f g 1 x

theorem step_mul (hf : Control σ n C δ f) (hg : Control σ n D δ g) (x : α) :
    ‖step σ n (fun y => f y*g y) x‖ ≤ C*D*(2*δ)^n := by
  induction n generalizing f g C D with
  | zero =>
    simp only [step,norm_mul,pow_zero,mul_one]
    have h₁ := hf 0 le_rfl x
    have h₂ := hg 0 le_rfl x
    simp only [step,pow_zero,mul_one] at h₁ h₂
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  | succ n ih =>
    have he : (fun y => f (σ y)*g (σ y)-f y*g y) = fun y =>
        (f (σ y)-f y)*g (σ y) + f y*(g (σ y)-g y) := funext fun _ => by ring
    rw [← step_next,he,step_add]
    exact (norm_add_le ..).trans ((add_le_add (ih hf.diff hg.lower.shift)
      (ih hf.lower hg.diff)).trans_eq (by ring))

theorem Control.mul (hf : Control σ n C δ f) (hg : Control σ n D δ g) :
    Control σ n (C*D) (2*δ) (fun x => f x*g x) :=
  fun _j hj x => step_mul (fun _ hi => hf _ (hi.trans hj)) (fun _ hi => hg _ (hi.trans hj)) x

theorem unit_control (σ : α → α) (n : ℕ) (hδ : 0 ≤ δ) : Control σ n 1 δ (fun _ => 1) := by
  intro j _ x
  cases j with
  | zero => simp [step]
  | succ j =>
    rw [← step_next,step_zero (fun _ _ => sub_self (1:ℂ)),norm_zero]
    positivity

theorem finite_product (hC : 0 ≤ C) (hδ : 0 ≤ δ) {F : ι → α → ℂ}
    (hF : ∀ i ∈ S, Control σ n C δ (F i)) :
    Control σ n (C^#S) (2^#S * δ) (fun x => ∏ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using unit_control σ n hδ
  | @insert i T hi ih =>
    have hu : δ ≤ 2^#T * δ :=
      le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    have he := ((hF i (mem_insert_self ..)).mono hC hδ hu).mul
      (ih fun j hj => hF j (mem_insert_of_mem hj))
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact he

end
end
end Collisions.Separate
