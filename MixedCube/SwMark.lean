module

public import MixedCube.SwDeck
public import MixedCube.ChooseHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Controlling the integral bandwidth without using the spectral margin -/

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
namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h
theorem enough : X^(l'-201*ξ) ≤ C/(100*K) := by
  have hp := h.kp
  rw [le_div_iff₀ (by positivity)]
  have he := h.fine.fix (c:=100) (by norm_num) (by norm_num)
  exact h.toAmbient.high ((h.pow _).mul (he.mul h.kSize.high h.xp) h.xp) h.modSize.low (by linarith [h.gap])

theorem markSize : Between X (mark C K) (l'-202*ξ) (l'+200*ξ) := by
  have hp := h.kp
  have hc := h.cp
  have ht := h.slack
  have he : ε ≤ l'-201*ξ := by
    have := h.tiny
    unfold ppm at this
    linarith [h.gap,h.toRegime.low]
  have hi := Marked.floor_half ((h.fine.two.trans (h.order he)).trans h.enough)
  refine ⟨(h.order (by linarith [h.gap] : l'-202*ξ ≤ l'-201*ξ-ε)).trans
    (h.fine.half (h.enough.trans hi)),by positivity,?_⟩
  refine (Nat.floor_le (by positivity : 0 ≤ C/(100*K))).trans ?_
  exact (div_le_div_of_nonneg_left hc.le hp (by linarith : K ≤ 100*K)).trans
    ((h.modSize.high.div h.kSize.low h.xp).weaken h.one (by linarith)).le

theorem markPos : 0 < mark C K := by exact_mod_cast h.markSize.pos h.xp

theorem markK : (mark C K:ℝ)*(100*K) ≤ C :=
  have := h.kp
  have := h.cp
  (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem markHigh : Cover X (mark C K:ℝ) (l'+ppm) :=
  h.markSize.high.weaken h.one (by linarith [h.tiny,ppm_pos])

theorem liftHigh : Cover X (2*E) (5000*ξ) := by
  rw [h.lift]
  exact (h.fine.c2.mul (h.pow _) h.xp).weaken h.one (by linarith [h.slack,h.gap])

theorem cut : R ≤ X^ppm * √L := by
  rw [Real.sqrt_eq_rpow]
  have hh := (h.lSize.real (by norm_num : (0:ℝ) ≤ 1/2) h.xp).low
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos h.xp ppm).le
  rw [← Real.rpow_add h.xp] at hm
  exact h.toAmbient.high h.rSize hm (by linarith [h.partner,h.tiny,ppm_pos])

end Deck

end
end
end Collisions.Switch
