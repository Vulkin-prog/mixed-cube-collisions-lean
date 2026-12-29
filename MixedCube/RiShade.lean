module

public import MixedCube.RiFibreSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # At most one small solution for each lifted residue -/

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

theorem match_price (hq : 0 < q) (hn : 0 < n) (hb : b.Coprime q)
    (hu : ∀ m ∈ box M, 6*n*m ≤ q) (a : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    (∑ m ∈ box M, if (m:ZMod q)*b = target a q then w else 0) ≤
      4*(w*shade n a q b) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hs := shade_nn n a q b
  by_cases hh : ∃ m ∈ box M, (m:ZMod q)*b = target a q
  · obtain ⟨m,hm,ht⟩ := hh
    rw [sum_eq_single_of_mem m hm,ite_eq_left ht]
    · have h₀ := near_shade hq hn hb (hu m hm) (ht.trans (target_coe a))
      linarith [mul_le_mul_of_nonneg_left h₀ hw]
    intro k hk he
    refine ite_eq_right fun hc => he ?_
    have h₀ := ((ZMod.isUnit_iff_coprime b q).mpr hb).mul_right_cancel (hc.trans ht.symm)
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h₀).eq_of_lt_of_lt
      (by nlinarith [hu k hk]) (by nlinarith [hu m hm])
  push Not at hh
  rw [sum_eq_zero (fun m hm => ite_eq_right (hh m hm))]
  positivity

theorem shade_dom (hq : 0 < q) (hn : 0 < n) (hu : ∀ m ∈ box M, 6*n*m ≤ q)
    (a : ℤ) (e : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ box M, ∑ b ∈ fibre q e (target a q) m, ‖f b‖^2) ≤
      4 * ∑ b ∈ units (q*e), ‖f b‖^2 * shade n a q b := by
  simp only [fibre,sum_filter (s:=units (q*e))]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun b hb => match_price hq hn
    (Nat.coprime_mul_iff_right.mp (mem_units.mp hb).2).1 hu a _ (sq_nonneg _)

end
end
end Collisions.Rise
