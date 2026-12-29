module

public import MixedCube.RiLaneFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Large sieve in a pair of adjacent modulus ranges -/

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

def sieveTerm (R : ℝ) (α : ℕ → ℂ) (J : Finset ℕ) (d : ℕ) :=
  (d.totient:ℝ)⁻¹ * chare (box R) α J d

theorem sieve_nn (R : ℝ) (α : ℕ → ℂ) (J : Finset ℕ) (d : ℕ) : 0 ≤ sieveTerm R α J d :=
  mul_nonneg (by positivity) (chare_nn ..)

theorem weighted_sieve (hx : Logs X Z) (hy : 0 < Y) (hu : Y ≤ X)
    (hn : 1 ≤ N) (hr : 0 < R) (hf : ∀ n ∈ box N, ‖α n‖ ≤ A) :
    ∑ d ∈ box Y, sieveTerm R α (box N) d ≤ Z^6*(N/R+R)*(N*(2*A^2)) := by
  have hn' := zero_lt_one.trans_le hn
  have hf' : FreeNumerator.l2 (box N) α ^2 ≤ N*(2*A^2) := by
    rw [FreeNumerator.l2_sq,← mul_assoc,mul_comm N]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (FreeNumerator.card_box hn'.le) (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun n hi => pow_le_pow_left₀ (norm_nonneg _) (hf n hi) _
  have hs := Progressions.one_length hx hy.le hu hn hr hf'
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Z^2/Y)) ?_)
  · rw [mul_sum]
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
      (Central.phi_price hx hy hu hd) (chare_nn ..)
  apply le_of_eq
  field_simp

theorem extended_sieve (hx : Logs X Z) (hy : 0 < Y) (hu : 2*Y ≤ X)
    (hn : 1 ≤ N) (hr : 0 < R) (hf : ∀ n ∈ box N, ‖α n‖ ≤ A) :
    ∑ d ∈ wide Y, sieveTerm R α (box N) d ≤ 2*(Z^6*(N/R+R)*(N*(2*A^2))) := by
  rw [two_mul,wide_sum]
  exact add_le_add (weighted_sieve hx hy (by linarith) hn hr hf)
    (weighted_sieve hx (by positivity) hu hn hr hf)

end
end
end Collisions.Rise
