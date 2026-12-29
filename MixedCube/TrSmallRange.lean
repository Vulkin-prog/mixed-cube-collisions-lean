module

public import MixedCube.TrSup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Extending an eventual estimate to every real scale at least three -/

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
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}

def Bound (η γ σ C : ℝ) (φ : ℝ → ℕ → ℕ → ℂ) : Prop :=
  ∀ X : ℝ, 3 ≤ X → Control X (level X η) (X^γ) (C*X^(1-σ)) φ

theorem Saving.bound (hf : Saving η φ) (hl : 0 < η) :
    ∃ γ σ C : ℝ, 0 < γ ∧ 0 < σ ∧ 0 < C ∧ Bound η γ σ C φ := by
  obtain ⟨γ,σ,hg,hs,h⟩ := hf
  let δ := min σ (1/2)
  have he : 0 < δ := by unfold δ;positivity
  have he' : δ ≤ 1/2 := min_le_right ..
  have he'' : δ ≤ σ := min_le_left ..
  obtain ⟨T,ht⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (3:ℝ)))
  obtain ⟨hT,hu⟩ := ht T le_rfl
  have hp : 0 < T := by linarith
  let C := 1+T^(1-σ)
  have hc : 0 < C := by unfold C;positivity
  refine ⟨γ,δ,C,hg,he,hc,?_⟩
  intro X hx
  have h₁ : 1 ≤ X := by linarith
  have h₂ : 0 < X := by linarith
  rcases le_total T X with hh|hh
  · refine (ht X hh).1.mono le_rfl ((Real.rpow_le_rpow_of_exponent_le h₁
      (show 1-σ ≤ 1-δ by linarith)).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  refine hT.reduce hh (Real.rpow_le_rpow h₂.le hh (by linarith))
    (Real.rpow_le_rpow h₂.le hh hg.le) ?_
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right hc.le (Real.one_le_rpow h₁ (by linarith)))

theorem Bound.maximal (hf : Bound η γ σ C φ) (hp : Prefix φ ψ) (hc : 0 < C)
    (hg : δ ≤ γ) (hs : 2*δ ≤ σ) (hx : 3 ≤ X) :
    maximal ψ X η δ ≤ (2*C) * X^(-δ) := by
  have h₁ : 1 ≤ X := by linarith
  have h₂ : 0 < X := by linarith
  refine ((hf X hx).mono (Real.rpow_le_rpow_of_exponent_le h₁ hg) le_rfl |>.maximal h₂ hp).trans ?_
  rw [← mul_assoc,mul_div_assoc,← Real.rpow_sub h₂]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)) (by positivity)

end
end
end Collisions.Transfer
