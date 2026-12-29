module

public import MixedCube.RiField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Simultaneous bounds on the initial and switched lengths -/

namespace Collisions.Rise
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
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem span_upper : (span Q M:ℝ)*(20*M) ≤ Q := by
  have := h.mp
  have := h.qp
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem span_le : (span Q M:ℝ) ≤ Q/M := by
  have := h.mp
  rw [le_div_iff₀ h.mp]
  linarith [h.span_upper,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span Q M)) h.mp.le]

theorem span_high : Cover X (span Q M:ℝ) (pulse s) := by
  refine ⟨by positivity,h.span_le.trans ((h.modSize.high.div h.mid.low h.xp).weaken h.one ?_).le⟩
  unfold pulse ppm
  linarith [h.tinyE]

theorem span_two : 2 ≤ Q/(20*M) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) h.mp)]
  refine h.toAmbient.high (h.c2.mul ((h.fix (c:=20) (by norm_num) (by norm_num)).mul h.mid.high
    h.xp) h.xp) h.modSize.low ?_
  linarith [h.level,h.weak,h.sp]

theorem span_pos : 0 < span Q M := Nat.floor_pos.mpr (by linarith [h.span_two])
theorem span_low : Q ≤ (span Q M:ℝ)*(40*M) := by
  have := h.mp
  unfold span
  linarith [(div_le_iff₀ (by positivity : 0 < 20*M)).mp (Marked.floor_half h.span_two)]

theorem extent_size : Cover X (extent K L Q E) (s-1/2) := by
  have hf := h.fix (c:=4) (by norm_num) (by norm_num)
  rw [extent,mul_assoc]
  have hl := h.modSize.mul (Between.id h.xp (4000*ξ)) h.xp
  rw [h.aux]
  exact ((hf.mul h.product.high h.xp).div hl.low h.xp).weaken h.one (by linarith [h.sp,h.weak])

theorem extent_prod : Cover X (extent K L Q E * span Q M) (l'-3900*ξ) := by
  have hf := h.fix (c:=4) (by norm_num) (by norm_num)
  have he := ((hf.mul h.product.high h.xp).div (le_refl (X^(4000*ξ))) h.xp).div h.mid.low h.xp
  have hp := h.mp
  have ht := h.qp
  have hw := h.ep
  have hv := h.extent_size.nn
  refine ⟨mul_nonneg hv (by positivity),?_⟩
  refine (mul_le_mul_of_nonneg_left h.span_le hv).trans (le_trans (le_of_eq ?_)
    (he.weaken h.one ?_).le)
  · unfold extent
    rw [← h.aux]
    field_simp
  linarith [h.weak,h.sp,h.partner]

theorem extent_eq : 4*K*L = extent K L Q E * (Q*E) :=
  (div_mul_cancel₀ _ h.dp.ne').symm

end Field

end
end
end Collisions.Rise
