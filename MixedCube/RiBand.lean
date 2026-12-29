module

public import MixedCube.RiPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Frequency profile of the Fejér-weighted conductor tail -/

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
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)
variable {P₁ P₂ : ℕ → ℕ → Finset ℕ} {u₅ v₅ : ℕ → ℕ → ℂ}
open FreeNumerator (recPhase recPhase_std ng AP)
open FreeNumerator.Kl (coeff coeff_nonneg)
open Progressions (rawTest)
open FreeNumerator.Conduct (chiDelta)
variable {v₁ v₂ v₃ : ℕ × ℕ}
variable {A₅ B₅ C₅ : ℕ → ℕ → ℂ} {π₁ π₂ : ℕ → ℕ → ℕ → ℂ}
open PrimeVariance (DC)
open Progressions (Test point point_read readChar onSet onSet_apply sum_high error)
open FreeNumerator.Conduct (twistI chare chare_nn pool mem_pool)
variable {χ ψ : DC d} {Ω : Finset (DC d)}
open Switch (lamp lamp_nn lamp_near triangle triangle_norm init_row)

def profile (D : ℝ) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) (j : ℤ) :=
  ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e),
     R (q*e) b * conj (R (q*e) b) * spin b q (a*j)

def lit (D : ℝ) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) (H : ℕ) :=
  ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), ‖R (q*e) b‖^2 * shade H a q b

theorem lit_nn (D : ℝ) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) (H : ℕ) :
    0 ≤ lit D E₀ a R H :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (shade_nn ..)

theorem profile_zero (D : ℝ) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) :
    ‖profile D E₀ a R 0‖ =
      ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), ‖R (q*e) b‖^2 := by
  simp only [profile,spin,mul_zero,zero_mul,e_zero,mul_one,Complex.mul_conj,← Complex.sq_norm,
    ← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (by positivity :
      0 ≤ ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), ‖R (q*e) b‖^2)]

theorem profile_sum (D : ℝ) (E₀ I : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) :
    ∑ i ∈ I, profile D E₀ a R i = inner D E₀ I a R R := by
  simp only [inner,oscillation,mul_sum,profile,shift_lane]

theorem profile_flip (D : ℝ) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) (j : ℤ) :
    profile D E₀ a R (-j) = profile D E₀ (-a) R j := by simp only [profile,mul_neg,neg_mul]

theorem lit_eq (hd : 0 ≤ D) (E₀ : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℂ) (H : ℕ) :
    (lit D E₀ a R H:ℂ) = triangle H (profile D E₀ a R) / (H:ℂ)^2 := by
  simp only [lit,Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
    triangle,profile]
  simp only [← shift_lane (J:=range H)]
  simp only [sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun q hq => sum_congr rfl fun b _ => ?_
  rw [shade_eq (lane_pos hd hq),triangle]
  simp only [sum_div,mul_sum,mul_div_assoc]

end
end
end Collisions.Rise
