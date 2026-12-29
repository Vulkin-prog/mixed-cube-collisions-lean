module

public import MixedCube.RiResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A full lane restricted by a divisor of the lifted modulus -/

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

def stride (f e : ℕ) := f / f.gcd e

theorem stride_pos (hf : 0 < f) (e : ℕ) : 0 < stride f e :=
  Nat.div_pos (Nat.gcd_le_left _ hf) (Nat.gcd_pos_of_pos_left _ hf)

theorem stride_dvd (hf : 0 < f) : f ∣ q*e ↔ stride f e ∣ q := by
  let g := f.gcd e
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hf
  have h₁ : g*(f/g) = f := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₂ : g*(e/g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc := Nat.coprime_div_gcd_div_gcd hp
  have he : f ∣ q*e ↔ f/g ∣ q*(e/g) := by
    conv_rhs => rw [← mul_dvd_mul_iff_left hp.ne',h₁,mul_left_comm g q,h₂]
  exact he.trans ⟨hc.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem lane_row (hd : 0 ≤ D) (e : ℕ) : Row (4*D) (lanes D e) := by
  refine ⟨fun _ h => lane_pos hd h,fun i hi =>
    ((FreeNumerator.mem_upto (by positivity)).mp (mem_filter.mp hi).1).2,?_⟩
  intro i hi j hj k hk hl
  exact (mem_lanes hd).mpr ⟨((mem_lanes hd).mp hi).1.trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans
      ((mem_lanes hd).mp hj).2⟩

theorem filtered (hi : Row H I) (hs : (I.card:ℝ) ≤ Q)
    (hn : 0 < n) (hd : 0 < d) (j : ℤ) :
    ‖∑ q ∈ I with d ∣ q, reciprocal n j q‖ ≤ baseCost n j Q := by
  have hh : AP I 1 := ⟨fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one],fun x hx y hy z h h' _ =>
    hi.convex x hx y hy z h h'⟩
  have ha := hh.divisible d
  rw [Nat.lcm_one_left] at ha
  exact on_ap hn hd (fun _ h => (mem_filter.mp h).2) ha
    ((Nat.cast_le.mpr (card_filter_le ..)).trans hs) j

end
end
end Collisions.Rise
