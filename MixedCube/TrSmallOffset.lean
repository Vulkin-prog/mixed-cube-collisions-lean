module

public import MixedCube.TrRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The small shifts inherit the stronger unit level -/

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

theorem scale_cost (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : (b:ℝ) ≤ X^(16*ρ)) :
    C * (X/d/b)^(1-σ) ≤ X^(1-12*ρ)/d := by
  have hp := h.xp
  have hd' := (h.level_div hd).1
  have hh := Complements.Central.below_power (h.scale_low hd hb hu)
    (show 0 ≤ σ by linarith [h.saved,h.gain]) hp
  have hv : 0 < X/d/b := by positivity
  have he : X/d/b*d ≤ X :=
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity : 0 ≤ X/d)
      (by exact_mod_cast hb : (1:ℝ) ≤ b)) (Nat.cast_nonneg d)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
  rw [le_div_iff₀ (by positivity),Real.rpow_sub hv,Real.rpow_one,← mul_div_assoc,
    div_mul_eq_mul_div,mul_assoc]
  have hz : Cover X (X/d/b*d) 1 := ⟨by positivity,he.trans_eq (Real.rpow_one _).symm⟩
  exact (((h.constant.mul hz hp).div hh hp).weaken h.one
    (by linarith [h.ep,h.saved,h.gain])).le

theorem small_control (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : (b:ℝ) ≤ X^(16*ρ)) :
    Control X (level X η/d) (X^ρ) (X^(1-12*ρ)/d) (scaled j d b) := by
  have hp := h.xp
  have hx : 3 ≤ X/d/b := h.high (h.fix (by norm_num) (by norm_num))
    (h.scale_low hd hb hu) (by linarith [h.small])
  exact ((h.unitBound _ hx).reduce le_rfl (h.scale_level hd hb hu)
    (h.scale_height hd hb hu) (h.scale_cost hd hb hu)).by_division hb (by positivity)

end Slack

end
end
end Collisions.Transfer
