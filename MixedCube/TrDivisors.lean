module

public import MixedCube.TrInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Corollary 1.4 for every gcd and every ordered divisor function -/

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

/-- Corollary 1.4. The supremum over (s,t] is inside the sums over c, d and q.
The two positive exponents can be taken in the ratio 1 to 6. -/
theorem corollary_1_4 (hj : 0 < j) (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ = 6*κ ∧ 0 < C ∧
      ∀ X : ℝ, 1 ≤ X → divisorTotal j X η κ ≤ C*X^(1-δ) := by
  obtain ⟨ε,θ,γ,σ,B,ρ,hr,hr',h⟩ := slack_exists hl hu j
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  have he := ht T le_rfl
  have hp := he.xp
  refine ⟨ρ,6*ρ,1+T^(1-6*ρ),hr,by positivity,rfl,by positivity,?_⟩
  intro X hx
  have hx' := zero_lt_one.trans_le hx
  rcases le_total T X with hh|hh
  · exact ((ht X hh).collect hj).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  exact (total_mono hx'.le hh hl hr j).trans ((he.collect hj).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow hx (by linarith)))))

end
end
end Collisions.Transfer
