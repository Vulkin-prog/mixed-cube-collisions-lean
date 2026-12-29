module

public import MixedCube.SwGoLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summation over the bounded parameters of the modulus switch -/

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
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
variable {p₃ p₄ : Badge}
variable {x₁ x₂ : Source} {z₃ z₄ : Destination}

theorem Scales.switched (hs : Scales N K L D R U E₀) (hx : Ambient X ε)
    (hu : U ≤ X^(30*ξ)) (hh : ε ≤ ξ) (he : E₀ ⊆ box E)
    (hd : ∀ p : Badge, p.OK U →
      Deck X ε ξ s l' (N/p.baseD) (K/p.i) (L/p.j) R H E p.baseD p.j (p.dir*a₁))
    (hi : Row H I) (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ (X^ε)^3) (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε)
    (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ‖∑ x ∈ sources N K L D U E₀, input I a₁ F₀ G₀ V₀ x‖ ≤ X^(2*s-1300*ξ) := by
  have hp := hx.xp
  rw [hs.identity I a₁ F₀ G₀ V₀]
  refine (norm_sum_le ..).trans ?_
  have hl (p : Badge) (hp : p ∈ labelsAt U) :=
    local_price ((label_iff hs.un).mp hp) hs.nn hs.kn hs.ln he
      (hd p ((label_iff hs.un).mp hp)) hi hf hg hv D
  refine (sum_le_sum hl).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : Cover X U (30*ξ) := ⟨hs.un,hu⟩
  have hy := hx.c2.mul (hc.nat 5 hp) hp
  have ht := ((hx.pow ε).nat 3 hp).mul (hx.pow ε) hp
  refine (mul_le_mul_of_nonneg_right (labels_le hs.un) (by positivity)).trans ?_
  exact ((hy.mul (ht.mul (hx.pow _) hp) hp).weaken hx.one (by push_cast;linarith [hx.pos])).le

end
end
end Collisions.Switch
