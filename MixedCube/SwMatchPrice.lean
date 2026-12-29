module

public import MixedCube.SwMatchBundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Recovering the reciprocal weight of the switched modulus -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
namespace Matchup
variable {j₁ : Joint e₁ e₂ l₁ l₂}
variable (h : Matchup X ε ξ s l' C K L R H E w t₂ a₁ r j₁)
include h
theorem toll_price (hz : X^z' = j₁.g * (t₂:ℝ)) :
    X^(2*s-l'+z'/2-385*ppm) ≤ √(l₁.gcd l₂:ℝ) * X^(2*s-l'-380*ppm) := by
  have hp := h.xp
  rw [j₁.gcd,Real.sqrt_eq_rpow]
  have hg := ((h.gband hz).real (by norm_num : (0:ℝ) ≤ 1/2) hp).low
  have he := mul_le_mul_of_nonneg_right hg (Real.rpow_pos_of_pos hp (2*s-l'-380*ppm)).le
  rw [← Real.rpow_add hp] at he
  exact (h.order (by linarith [h.tiny,ppm_pos])).trans he

theorem entry (hi : Row H I) (hb : b.Coprime r) (hl : l₁.Coprime (r*e₁))
    (hm : l₂.Coprime (r*e₂)) (o t : ℤ) :
    (r:ℝ)*‖gram C I b w r (wheel R E w) (mark C K) o a₁ t (e₁,l₁) (e₂,l₂)‖ ≤
      (1+(w:ℝ))*bill I (10*C^2/(mark C K)/E) (X^(2*s-l'-380*ppm)) r (e₁,l₁) (e₂,l₂) := by
  obtain ⟨z,hz⟩ := h.gt
  have hr := h.rp
  have hu := j₁.price (h.bundle hz hi) hr h.nz h.wp h.smallw hb hl hm
    (wheel_pos R E h.wp) h.wd h.markPos h.narrow h.lower h.upper h.ep
    ((mem_box h.ep.le).mp h.leftE).1.le o t
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_left_comm,mul_add,← mul_div_assoc, mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  simp only [toll]
  split
  · rw [mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
    exact h.toll_price hz
  simp

end Matchup

end
end
end Collisions.Switch
