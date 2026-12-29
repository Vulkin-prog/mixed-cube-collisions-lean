module

public import MixedCube.RiSifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The square of the sum of absolute values over the original moduli -/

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
open Progressions (delta_high delta_zero)
open FreeNumerator.Conduct (zeta lifted)
open DirichletCharacter (changeLevel conductor_changeLevel)
open Complements.Central (target target_coe target_unit in_box)
variable {Q₀' : Finset ℕ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem global_sq (hj : J ⊆ box Q) (hc : ∀ q ∈ J, IsCoprime (q:ℤ) a₁) (he : E₀ ⊆ box E)
    (hb : ∀ m ∈ box M, ‖β m‖ ≤ X^ε) (α : ℕ → ℂ) :
    let R := remainder (K*L) (X^ξ) α
    (∑ q ∈ J, ‖∑ e ∈ E₀, sift M (K*L) (X^ξ) α β a₁ q e‖)^2 ≤
      64*M*E^2*(X^ε)^2 * (Q * lit (Q*E) E₀ a₁ R (span Q M)) := by
  let R := remainder (K*L) (X^ξ) α
  let f := sift M (K*L) (X^ξ) α β a₁
  let g (e q : ℕ) := ∑ b ∈ units (q*e), ‖R (q*e) b‖^2 * shade (span Q M) a₁ q b
  have ht (q : ℕ) (hq : q ∈ J) : ‖∑ e ∈ E₀, f q e‖^2 ≤
      E₀.card * (16*M*E*(X^ε)^2 * ∑ e ∈ E₀, g e q) := by
    refine (cauchy _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun e he' => h.sift_sq (hj hq) (he he') (hc q hq) hb α
  have hs := sum_le_sum ht
  rw [← mul_sum,← mul_sum,sum_comm] at hs
  have hu : ∑ e ∈ E₀, ∑ q ∈ J, g e q ≤ lit (Q*E) E₀ a₁ R (span Q M) := by
    refine sum_le_sum fun e he' => sum_le_sum_of_subset_of_nonneg
      (fun q hq => h.lane_mem (hj hq) (he he')) ?_
    exact fun q _ _ => sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (shade_nn ..)
  have hc' : (J.card:ℝ) ≤ 2*Q :=
    (Nat.cast_le.mpr <| card_le_card hj).trans (FreeNumerator.card_box h.qp.le)
  have hM := h.mp
  have hE := h.ep
  have hQ := h.qp
  have hn := lit_nn (Q*E) E₀ a₁ R (span Q M)
  have hv := hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
  have hh := hv.trans (mul_le_mul_of_nonneg_right (h.lifts he) (by positivity))
  have hz : (∑ q ∈ J, ‖∑ e ∈ E₀, f q e‖)^2 ≤
      J.card * ∑ q ∈ J, ‖∑ e ∈ E₀, f q e‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun q => ‖∑ e ∈ E₀, f q e‖)
  refine hz.trans ((mul_le_mul hc' hh (by positivity) (by positivity)).trans_eq ?_)
  dsimp only [R]
  ring

end Field

end
end
end Collisions.Rise
