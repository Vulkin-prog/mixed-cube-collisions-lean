module

public import MixedCube.RiOff
public import MixedCube.ConductorCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Orthogonality of conductor components on reduced residue classes -/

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

variable [NeZero d]

theorem reduced_orthogonal (χ ψ : DC d) :
    ∑ b ∈ units d, conj (χ b) * ψ b = if χ = ψ then (d.totient:ℂ) else 0 := by
  let ρ := ψ * χ⁻¹
  have he : ∑ b ∈ units d, conj (χ b) * ψ b = ∑ x, ρ x := by
    rw [units,sum_filter,← Marked.sum_residues]
    refine sum_congr rfl fun b _ => ?_
    by_cases hc : b.Coprime d
    · rw [ite_eq_left hc,mul_comm,← Marked.dc_inverse]
      rfl
    rw [ite_eq_right hc,MulChar.map_nonunit ρ (mt (ZMod.isUnit_iff_coprime b _).mp hc)]
  rw [he]
  by_cases hh : χ = ψ
  · rw [ite_eq_left hh,show ρ = 1 from mul_inv_eq_one.mpr hh.symm,
      MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  rw [ite_eq_right hh]
  exact MulChar.sum_eq_zero_of_ne_one fun ht => hh (mul_inv_eq_one.mp ht).symm

theorem point_orthogonal (P : Test) (χ ψ : DC d) :
    ∑ b ∈ units d, point P b χ * conj (point P b ψ) =
      if χ = ψ then (d.totient:ℂ)⁻¹ * (‖readChar P χ‖^2:ℝ) else 0 := by
  let C := (d.totient:ℂ)⁻¹ ^ 2 * (readChar P χ * conj (readChar P ψ))
  have hh (b : ℕ) (_ : b ∈ units d) :
      point P b χ * conj (point P b ψ) = C * (conj (χ b) * ψ b) := by
    simp only [point_read,C,map_mul,map_inv₀,map_natCast,starRingEnd_self_apply]
    ring
  rw [sum_congr rfl hh,← mul_sum,reduced_orthogonal]
  have hp := Nat.totient_pos.mpr (NeZero.pos d)
  by_cases h : χ = ψ
  · subst ψ
    rw [ite_eq_left rfl,ite_eq_left rfl,Complex.sq_norm]
    unfold C
    rw [Complex.mul_conj]
    field_simp
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

end
end
end Collisions.Rise
