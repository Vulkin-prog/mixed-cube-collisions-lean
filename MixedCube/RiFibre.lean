module

public import MixedCube.RiTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Projection onto an entire fibre under reduction of the modulus -/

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

def fibre (q e c m : ℕ) : Finset ℕ := (units (q*e)).filter fun (b:ℕ) => (m:ZMod q)*b = c

theorem fibre_indicator [NeZero q] (hc : c.Coprime q) (m b : ℕ) :
    (if (m:ZMod q)*b = c then (1:ℂ) else 0) =
      (q.totient:ℂ)⁻¹ * ∑ χ : DC q, zeta c m χ * χ b := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  simp only [zeta,mul_assoc,← map_mul,FreeNumerator.Conduct.all_char hc]
  split <;> simp [hp.ne']

theorem fibre_trace [NeZero q] [NeZero (q*e)] (hc : c.Coprime q) (W : ℝ) (m n : ℕ) :
    ∑ b ∈ fibre q e c m, chiDelta W (q*e) b n =
      if n.Coprime e then chiDelta W q c (m*n) else 0 := by
  have hh (b : ℕ) (_ : b ∈ units (q*e)) :
      (if (m:ZMod q)*b = c then chiDelta W (q*e) b n else 0) =
      ∑ χ : DC q, ((q.totient:ℂ)⁻¹ * zeta c m χ) * (χ b * chiDelta W (q*e) b n) := by
    conv_rhs => simp only [← mul_assoc,← sum_mul]
    simp only [mul_assoc,← mul_sum]
    rw [← mul_assoc,← fibre_indicator hc,ite_mul,one_mul,zero_mul]
  rw [fibre,sum_filter,sum_congr rfl hh,sum_comm]
  simp only [← mul_sum,trace_lift]
  by_cases hn : n.Coprime e
  · rw [ite_eq_left hn,delta_high hc,sum_filter,mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [ite_eq_left hn]
    by_cases hw : W < (χ.conductor:ℝ)
    · rw [ite_eq_left hw,ite_eq_left hw,zeta,zeta,Nat.cast_mul,map_mul]
      ring
    rw [ite_eq_right hw,ite_eq_right hw,mul_zero,mul_zero]
  simp [hn]

end
end
end Collisions.Rise
