module

public import MixedCube.SwCoincidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound on one entry of the quadratic form -/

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
namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)
theorem price
    (hs : Bundle X s l' z' C (j₁.level w) (r*j₁.z) (j₁.width r w)
      j₁.u j₁.v (a₁*j₁.a) (-a₁*j₁.b) I I)
    (hr : 0 < r) (ha : a₁ ≠ 0) (hw : 0 < w) (hw' : (w:ℝ) ≤ X^ppm)
    (hb : b.Coprime r) (hl : l₁.Coprime (r*e₁)) (hm : l₂.Coprime (r*e₂))
    (hf : 0 < d) (hd : j₁.width r w ∣ d)
    (hn : 0 < n) (hu : ((n*j₁.width r w:ℕ):ℝ) ≤ C/2)
    (hlo : X^(l'-4*ppm)*r ≤ ((n*j₁.width r w:ℕ):ℝ))
    (hhi : ((n*j₁.width r w:ℕ):ℝ) ≤ X^jHigh s l')
    (he : 0 < E) (he' : E ≤ e₁)
    (o t : ℤ) :
    ‖gram C I b w r d n o a₁ t (e₁,l₁) (e₂,l₂)‖ ≤ (1+(w:ℝ)) *
      ((hits I (e₁,l₁) (e₂,l₂)).card * (10*C^2/n/E/r) +
        if l₁ ≡ l₂ [MOD r] then X^(2*s-l'+z'/2-385*ppm)/r else 0) := by
  have hp := hs.basic.modpos
  have hx := hs.basic.xp
  have h0 : 0 ≤ (if l₁ ≡ l₂ [MOD r] then X^(2*s-l'+z'/2-385*ppm)/r else 0) := by
    split <;> positivity
  rw [j₁.gram_eq hp hw hr]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (j₁.classes_card hr hl hm b w o) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun μ hμ => ?_
  rw [ite_eq_left (j₁.diff hb hμ),j₁.split_bill ha]
  refine (norm_add_le ..).trans (add_le_add ?_ (hs.live hf hd hw hw' hr hlo hhi μ t (-t)))
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  rw [pairBill,norm_mul,duet_one,one_mul]
  refine (sweep_norm hp hf hd hs.cop hn hu μ _).trans ?_
  have h₁ : E*r ≤ (j₁.width r w:ℝ) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (j₁.width_ge hw r)
    rw [Nat.cast_mul,mul_comm] at hh
    exact (mul_le_mul_of_nonneg_right he' (by positivity)).trans hh
  rw [div_div,div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left h₁ (by positivity))

end Joint

end
end
end Collisions.Switch
