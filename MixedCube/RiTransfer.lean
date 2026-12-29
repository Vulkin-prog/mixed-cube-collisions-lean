module

public import MixedCube.RiRecover
public import MixedCube.SingleInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Return to the undivided bilinear factor and the original trilinear test -/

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
open Progressions (triangular combine combine_onSet_comm combine_apply pair_apply dilate_right
  common_dilate displaced displaced_apply displaced_point common Near SplitSize DispersionPlan
  AboveEstimate AboveRange Uniformity)
open Complements.Central (Point moduli)

theorem reopen (hk : 0 ≤ K) (hl : 0 ≤ L) (M W : ℝ) (G V F : ℕ → ℂ) (a : ℤ) (q : ℕ) :
    error (triangular K L M G V F) W q (target a q) =
      single M (K*L) W (join K L G V) F a q := by
  rw [triangular,← combine_onSet_comm,error,combine_apply,onSet_apply,single]
  refine sum_congr rfl fun m _ => congrArg (F m * ·) ?_
  simp only [pair_apply,mul_sum,← mul_assoc (G _) (V _)]
  rw [← open_join hk hl G V (fun n => chiDelta W q (target a q) (m*n))]
  exact (sum_subset (wide_sub (mul_nonneg hk hl)) fun n _ hn => by
    rw [not_not.mp (mt (join_support (G₀:=G) (V₀:=V) hk hl) hn),zero_mul]).symm

theorem Field.estimate (h : Field X ε ξ s l' (b*M) K L Q E) (hp : E ≤ 2*((auxiliaries E).card:ℝ)*Real.log (2*E))
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) (hb : 0 < b) (hm : 0 ≤ M)
    (hf : Point M (X^ε) F₀) (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ∑ q ∈ box Q, common (triangular K L M G₀ V₀ F₀) a₁ b (X^ξ) q ≤ X^(1-ξ/4) := by
  refine (common_dilate _ _ _ _ _).trans ?_
  rw [triangular,dilate_right,displaced_apply hb hm]
  have hx := h.xp
  refine le_trans (le_of_eq ?_) (h.recover hp (J:=moduli a₁ Q) (filter_subset ..)
    (fun q hq => (mem_filter.mp hq).2) ha hh
    (displaced_point hb hm (by positivity) hf) hg hv)
  exact sum_congr rfl fun q _ => congrArg norm (reopen h.kp.le h.lp.le _ _ _ _ _ _ _)

end
end
end Collisions.Rise
