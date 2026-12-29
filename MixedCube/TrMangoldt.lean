module

public import MixedCube.TrHB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Maximal prefixes of the high conductor part of the prime signal -/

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
open scoped ArithmeticFunction

theorem Products.prime (hu : Products X η ν γ σ 14) (hx : Ambient X ε) (he : 20*ε ≤ σ) :
    Control X (level X η) (X^γ) (X^(1-σ/2)) (response ArithmeticFunction.vonMangoldt (X^ν)) := by
  have hp := hx.xp
  have hl (n : ℕ) (hn : (n:ℝ) ≤ X) :
      Λ n = ∑ j ∈ range 7, FreeNumerator.HB.sign 7 j * row (threshold X) j n :=
    FreeNumerator.HB.identity (by norm_num) (by positivity) (by linarith : (n:ℝ) ≤ 2*(X/2))
  refine Control.mix (a₀:=row (threshold X)) hl
    (fun j hj => hu.row_price hx (mem_range.mp hj)) ?_
  have hb := sum_le_sum (s:=range 7)
    (fun j _ => FreeNumerator.HB.sign_bound hx.scale 7 j)
  rw [sum_const,nsmul_eq_mul,card_range] at hb
  have hs := (hx.fix (c:=(↑(7:ℕ):ℝ)) (by norm_num) (by norm_num)).mul ((hx.pow ε).nat 7 hp) hp
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans
    ((hs.mul ((hx.pow ε).mul (hx.pow _) hp) hp).weaken hx.one
      (by push_cast;linarith [hx.pos])).le

theorem mangoldt_high (hl : 0 < η) (hu : η < 1/19200) :
    ∃ ν γ σ : ℝ, 0 < ν ∧ ν ≤ 1/100 ∧ 0 < γ ∧ 0 < σ ∧
      ∀ᶠ X : ℝ in atTop, Control X (level X η) (X^γ) (X^(1-σ))
        (response ArithmeticFunction.vonMangoldt (X^ν)) := by
  obtain ⟨ξ,hx,h⟩ := plain_products hl hu
  let ν := min ξ (1/100)
  have hn : 0 < ν := by unfold ν;positivity
  obtain ⟨γ,hg,hp⟩ := h ν hn (min_le_left ..)
  obtain ⟨σ,hs,hh⟩ := hp 14
  let ε := min (σ/20) (1/10^6)
  have he : 0 < ε := by unfold ε;positivity
  refine ⟨ν,γ,σ/2,hn,min_le_right ..,hg,by positivity,?_⟩
  filter_upwards [hh,ambient_eventually he (min_le_right ..)] with X ht ha
  exact ht.prime ha (by linarith [show ε ≤ σ/20 from min_le_left ..])

end
end
end Collisions.Transfer
