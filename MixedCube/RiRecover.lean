module

public import MixedCube.RiTotalDelete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound for the complete unsifted sum -/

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
theorem combined (hj : J ⊆ box Q) (hc : ∀ q ∈ J, IsCoprime (q:ℤ) a₁)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) (hb : ∀ m ∈ box M, ‖β m‖ ≤ X^ε)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ((auxiliaries E).card:ℝ) * (∑ q ∈ J,
      ‖single M (K*L) (X^ξ) (join K L G₀ V₀) β a₁ q‖) ≤
      X^(1+ξ/100) + E*X^(1-ξ/3) := by
  let α := join K L G₀ V₀
  let f := single M (K*L) (X^ξ) α β a₁
  let g := sift M (K*L) (X^ξ) α β a₁
  refine le_trans ?_ (add_le_add (h.deletion hj hc hh hb hg hv)
    (h.gained hj hc (aux_sub E) ha hh hb hg hv))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have ht := norm_le_norm_sub_add (∑ _e ∈ auxiliaries E, f q) (∑ e ∈ auxiliaries E, g q e)
  rw [← sum_sub_distrib,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at ht
  exact ht

theorem lower_aux (hp : E ≤ 2*((auxiliaries E).card:ℝ)*Real.log (2*E)) :
    E ≤ (X^ε)^2 * ((auxiliaries E).card:ℝ) := by
  have he := h.top h.eScale (by linarith [h.little])
  have hl := Real.log_le_log (by linarith [h.ep] : 0 < 2*E) (by linarith : 2*E ≤ 2*X)
  have hc : 2*Real.log (2*E) ≤ (X^ε)^2 := by
    exact (by linarith [h.logs.log,h.logs.pos] : 2*Real.log (2*E) ≤ X^ε).trans
      (le_self_pow₀ h.logs.one (by decide : (2:ℕ) ≠ 0))
  exact hp.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))

theorem recover (hp : E ≤ 2*((auxiliaries E).card:ℝ)*Real.log (2*E))
    (hj : J ⊆ box Q) (hc : ∀ q ∈ J, IsCoprime (q:ℤ) a₁)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) (hb : ∀ m ∈ box M, ‖β m‖ ≤ X^ε)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ∑ q ∈ J, ‖single M (K*L) (X^ξ) (join K L G₀ V₀) β a₁ q‖ ≤ X^(1-ξ/4) := by
  have hx := h.xp
  apply (mul_le_mul_iff_right₀ h.ep).mp
  refine (mul_le_mul_of_nonneg_right (h.lower_aux hp) (by positivity)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.combined hj hc ha hh hb hg hv)
    (by positivity : 0 ≤ (X^ε)^2)).trans ?_
  have hc := (h.pow (1+ξ/100)).div (le_of_eq h.aux.symm) hx
  have hd := ((h.pow ε).nat 2 hx).mul (h.pair hc (h.pow (1-ξ/3))) hx
  have hs := (hd.weaken h.one (s:=1-ξ/4) (by
    push_cast
    rw [max_eq_right (by linarith [h.sp])]
    linarith [h.slack,h.pos])).le
  conv_rhs => rw [mul_comm]
  apply (div_le_iff₀ h.ep).mp
  refine le_trans (le_of_eq ?_) hs
  have := h.ep
  field_simp

end Field

end
end
end Collisions.Rise
