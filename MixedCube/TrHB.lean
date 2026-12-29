module

public import MixedCube.TrLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Seven convolutions for the high part of the von Mangoldt function -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)

def threshold (X : ℝ) := truncation (X/2) 7
def firstFactors (X : ℝ) (j : ℕ) := muSmall (threshold X)^(j+1) * ones^j

theorem short_mu (hx : 1 ≤ X) : Plain X (muSmall (threshold X)) := by
  constructor
  · intro n
    simp only [muSmall,ArithmeticFunction.coe_mk]
    split
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
    simp
  left
  intro n hn
  simp only [muSmall,ArithmeticFunction.coe_mk] at hn
  have hh : (n:ℝ) ≤ threshold X := le_of_not_gt fun h => hn (ite_eq_right h.not_ge)
  rw [threshold,truncation,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))

theorem Products.term (hu : Products X η ν γ σ 14) (hx : 1 ≤ X) (hj : j < 7) (r : ℕ) :
    Control X (level X η) (X^γ) (X^(1-σ))
      (response (firstFactors X j * after r) (X^ν)) := by
  let a : Slot j → Fn := Sum.elim (Sum.elim (fun _ => muSmall (threshold X)) (fun _ => ones))
    (fun _ => after r)
  have he : firstFactors X j * after r = ∏ i : Slot j, a i := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι:=Unit)]
    simp [firstFactors,a]
  rw [he]
  refine hu (Slot j) (by rw [FreeNumerator.HB.slot_count];omega) a ?_
  rintro ((i|i)|i)
  · exact short_mu hx
  · exact ones_plain _
  exact after_plain ..

theorem Products.row_price (hu : Products X η ν γ σ 14) (hx : Ambient X ε) (hj : j < 7) :
    Control X (level X η) (X^γ) (X^ε*X^(1-σ)) (response (row (threshold X) j) (X^ν)) := by
  have hp := hx.xp
  exact Control.mix (a₀:=fun r => firstFactors X j * after r)
    (fun n hn => mix_conv (logarithm hp.le) (firstFactors X j) hn)
    (fun i _ => hu.term hx.one hj i)
    (mul_le_mul_of_nonneg_right (increments hx) (by positivity))

end
end
end Collisions.Transfer
