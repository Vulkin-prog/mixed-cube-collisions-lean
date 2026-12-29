module

public import MixedCube.TrSlack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Level and height inequalities after division by a small shift -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

namespace Slack
variable (h : Slack X ε η θ γ σ C ρ j)
include h

theorem scale_low (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : (b:ℝ) ≤ X^(16*ρ)) :
    X^(0.4:ℝ) ≤ X/d/b := by
  obtain ⟨hp,hh⟩ := h.level_div hd
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have he := (h.factor (by exact_mod_cast hb : (1:ℝ) ≤ b) hu).high
  have hf : Cover X (d:ℝ) (1/2+η) := ⟨by positivity,hh⟩
  exact h.top (((h.pow _).mul he h.xp).mul hf h.xp) (by linarith [h.tiny,h.eta])

theorem scale_level (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : (b:ℝ) ≤ X^(16*ρ)) :
    level X η/d ≤ level (X/d/b) θ := by
  have hp := h.xp
  have hd' := (h.level_div hd).1
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have he : 1/2+θ ≤ 1 := by linarith [h.upper]
  have hv : level (X/d/b) θ * (d:ℝ)^(1/2+θ) * (b:ℝ)^(1/2+θ) = level X θ := by
    unfold level
    rw [mul_right_comm,← Real.mul_rpow (by positivity) (by positivity),
      div_mul_cancel₀ _ (by positivity),← Real.mul_rpow (by positivity) (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (by positivity : 0 < (b:ℝ)) (1/2+θ))
  refine le_trans (b:=level X θ) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left ((Real.rpow_le_self_of_one_le hb₁ he).trans hu)
      (show 0 ≤ level X η by unfold level;positivity)).trans ?_
    unfold level
    rw [← Real.rpow_add hp]
    exact h.order (by linarith [h.move,h.gain])
  rw [← hv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hd₁ he) (by unfold level;positivity)) (by positivity)

theorem scale_height (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : (b:ℝ) ≤ X^(16*ρ)) :
    (b:ℝ)*X^ρ ≤ (X/d/b)^γ := by
  have hb' : Cover X (b:ℝ) (16*ρ) := ⟨by positivity,hu⟩
  have hp := Complements.Central.below_power (h.scale_low hd hb hu)
    (show 0 ≤ γ by linarith [h.height,h.gain]) h.xp
  exact h.high (hb'.mul (h.pow _) h.xp) hp (by linarith [h.height,h.gain])

end Slack

end
end
end Collisions.Transfer
