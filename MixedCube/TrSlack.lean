module

public import MixedCube.TrChangeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Fixed margins for shifts, heights and the final divisor sum -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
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
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

structure Slack (X ε η θ γ σ C ρ : ℝ) (j : ℕ) extends Ambient X ε where
  lower : 0 < η
  upper : θ < 1/19200
  gain : 0 < ρ
  tiny : ρ ≤ 1/10000
  move : 100*ρ ≤ θ - η
  height : 100*ρ ≤ γ
  saved : 100*ρ ≤ σ
  cost : (2*(j:ℝ)+10)*ε ≤ ρ
  constant : Cover X C ε
  unitBound : Bound θ γ σ C (response (divisor j) 1)

theorem slack_exists (hl : 0 < η) (hu : η < 1/19200) (j : ℕ) :
    ∃ ε θ γ σ C ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧
      ∀ᶠ X : ℝ in atTop, Slack X ε η θ γ σ C ρ j := by
  let θ := (η+1/19200)/2
  have ht : η < θ := by unfold θ;linarith
  have ht' : θ < 1/19200 := by unfold θ;linarith
  obtain ⟨γ,σ,C,hg,hs,hc,h⟩ := (tuple_saving (hl.trans ht) ht' j).bound (hl.trans ht)
  let ρ := min (1/10000) (min ((θ-η)/100) (min (γ/100) (σ/100)))
  have hr : 0 < ρ := by have := sub_pos.mpr ht;unfold ρ;positivity
  have hr' : ρ ≤ 1/10000 := min_le_left ..
  obtain ⟨hm,hH,hS⟩ := (show ρ ≤ (θ-η)/100 ∧ ρ ≤ γ/100 ∧ ρ ≤ σ/100 from by
    simp only [← le_min_iff]; exact min_le_right ..)
  let ε := min (ρ/(2*j+10:ℝ)) (1/10^6)
  have he : 0 < ε := by unfold ε;positivity
  have he' : (2*(j:ℝ)+10)*ε ≤ ρ :=
    (le_div_iff₀' (by positivity)).mp (min_le_left ..)
  refine ⟨ε,θ,γ,σ,C,ρ,hr,hr',?_⟩
  filter_upwards [ambient_eventually he (min_le_right ..),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop C)] with X hx hX
  exact ⟨hx,hl,ht',hr,hr',by linarith,by linarith,by linarith,he',⟨hc.le,hX⟩,h⟩

namespace Slack
variable (h : Slack X ε η θ γ σ C ρ j)
include h

theorem ep : 10*ε ≤ ρ := by nlinarith [h.cost,h.pos,Nat.cast_nonneg (α:=ℝ) j]
theorem eta : η < 1/19200 := by linarith [h.upper,h.gain,h.move]
theorem span_level : 1 ≤ level X η ∧ level X η ≤ X := level_range h.one h.lower h.eta
theorem level_div (hd : d ∈ upto (level X η)) :
    0 < d ∧ (d:ℝ) ≤ level X η := (mem_upto (zero_le_one.trans h.span_level.1)).mp hd
theorem divisor_size (hd : d ∈ upto (level X η)) : tau d ≤ X^ε :=
  h.tau_bound ((h.level_div hd).2.trans (h.span_level.2.trans
    (le_self_pow₀ h.one (by decide))))
end Slack

end
end
end Collisions.Transfer
