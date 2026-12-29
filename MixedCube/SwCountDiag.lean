module

public import MixedCube.SwHitCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Identical products after exchanging the two interval coordinates -/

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
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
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

theorem boxed {X : ℝ} (hx : 0 ≤ X) (hi : i ∈ box X) : 0 < i ∧ (i:ℝ) ≤ 2*X := by
  obtain ⟨hl,hu⟩ := (mem_box hx).mp hi
  exact ⟨by exact_mod_cast hx.trans_lt hl,hu⟩

theorem count_diag (hx : Ambient X ε) (he : 0 ≤ E) (hl : 0 ≤ L)
    (hh : 0 ≤ H) (hi : Row H I) (ht : 4*E*H*L ≤ X^20) :
    ∑ p ∈ box E ×ˢ box L, ∑ q ∈ box E ×ˢ box L, ((hits I p q).card:ℝ) ≤
      4*E*H*L*(X^ε)^2 := by
  rw [count_eq]
  have h0 := hx.xp
  refine le_trans (b := ∑ _ ∈ box E ×ˢ I ×ˢ box L, (X^ε)^2) (sum_le_sum ?_) ?_
  · rintro ⟨e,i,l⟩ hz
    obtain ⟨he',hil⟩ := mem_product.mp hz
    obtain ⟨hi',hl'⟩ := mem_product.mp hil
    obtain ⟨hep,heu⟩ := boxed he he'
    obtain ⟨hlp,hlu⟩ := boxed hl hl'
    have hw : ((e*i*l:ℕ):ℝ) ≤ X^20 := by
      push_cast
      refine le_trans ?_ ht
      rw [show 4*E*H*L = 2*E*H*(2*L) by ring]
      exact mul_le_mul (mul_le_mul heu (hi.high i hi') (by positivity) (by positivity))
        hlu (by positivity) (by positivity)
    have := hi.pos i hi'
    exact (triples_card (n:=e*i*l) (by positivity) ..).trans
      (pow_le_pow_left₀ (by unfold tau;positivity) (hx.tau_bound hw) _)
  rw [sum_const,nsmul_eq_mul,card_product,card_product]
  push_cast
  rw [show 4*E*H*L = 2*E*(H*(2*L)) by ring]
  gcongr
  · exact FreeNumerator.card_box he
  · exact hi.card hh
  · exact FreeNumerator.card_box hl

end
end
end Collisions.Switch
