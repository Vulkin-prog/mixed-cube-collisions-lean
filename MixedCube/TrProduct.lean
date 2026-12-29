module

public import MixedCube.TrMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The common maximal estimate for the prime and divisor transfers -/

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

def Products (X η ν γ σ : ℝ) (k : ℕ) :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ k →
    ∀ a : ι → Fn, (∀ i, Plain X (a i)) →
      Control X (level X η) (X^γ) (X^(1-σ)) (response (∏ i, a i) (X^ν))

theorem plain_products (hl : 0 < η) (hu : η < 1/19200) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ξ → ∃ γ : ℝ, 0 < γ ∧
      ∀ k : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℝ in atTop, Products X η ν γ σ k := by
  obtain ⟨μ,ξ,hm,_,hξ,h⟩ := rectangular_uniform η hl hu
  refine ⟨ξ,hξ,?_⟩
  intro ν hn hn'
  obtain ⟨ω,hw,hw',hs⟩ := h ν hn hn'
  refine ⟨ω/2,by positivity,?_⟩
  intro k
  obtain ⟨z,hz,hh⟩ := hs k
  obtain ⟨ρ,u,ε,hr⟩ := Margins.choose hm hw k
  refine ⟨u/3,by linarith [hr.rate],?_⟩
  filter_upwards [hh,ambient_eventually hr.ep (hr.eps hw'),
    (tendsto_rpow_atTop hr.ep).eventually (eventually_ge_atTop ((2:ℝ)^k))]
    with X hx ha hb
  intro ι _ hi a hai
  have ht : SetUp X ε η μ ν ω z ρ u k := ⟨ha,hr,hb,hl,hu,hz,hx⟩
  exact ht.controls hi le_rfl (ha.order (by linarith)) hai

end
end
end Collisions.Transfer
