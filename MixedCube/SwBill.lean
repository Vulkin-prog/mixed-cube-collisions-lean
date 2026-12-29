module

public import MixedCube.SwCountLive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two positive majorants for the matrix entries -/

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

def bill (I : Finset ℕ) (D F : ℝ) (r : ℕ) (p q : ℕ × ℕ) :=
  (hits I p q).card * D + toll r p.2 q.2 * F

theorem bill_nn (hd : 0 ≤ D) (hf : 0 ≤ F) (I : Finset ℕ) (r : ℕ) (p q : ℕ × ℕ) :
    0 ≤ bill I D F r p q :=
  add_nonneg (by positivity) (mul_nonneg (toll_nn ..) hf)

theorem charge (hx : Levels.Budget X) (hx' : Ambient X ε) (hr : 0 ≤ R)
    (he : 0 ≤ E) (hl : 0 ≤ L) (hh : 0 ≤ H) (hi : Row H I)
    (hu : 2*L ≤ X^20) (hr' : R ≤ X^ppm * √L) (ht : 4*E*H*L ≤ X^20)
    (hd : 0 ≤ D) (hf : 0 ≤ F) :
    ∑ r ∈ upto R, ∑ p ∈ box E ×ˢ box L, ∑ q ∈ box E ×ˢ box L, bill I D F r p q ≤
      R*(4*E*H*L*(X^ε)^2)*D + 32*E^2*L^2*(X^ppm)^2*F := by
  have hp := hx.xp
  simp only [bill,sum_add_distrib,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hd) (mul_le_mul_of_nonneg_right ?_ hf)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (Progressions.upto_card hr) (count_diag hx' he hl hh hi ht)
      (by positivity) hr
  have hb (r : ℕ) :
      ∑ p ∈ box E ×ˢ box L, ∑ q ∈ box E ×ˢ box L, toll r p.2 q.2 =
        ((box E).card:ℝ)^2 * ∑ l ∈ box L, ∑ m ∈ box L, toll r l m := by
    simp only [sum_product,sum_const,nsmul_eq_mul,← mul_sum,sq,mul_assoc]
  simp_rw [hb,← mul_sum]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (FreeNumerator.card_box he) 2)
    (toll_sum hx.toAmbient hr hl hu hr') (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => toll_nn ..) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Switch
