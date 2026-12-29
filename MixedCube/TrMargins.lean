module

public import MixedCube.TrPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Parameter order for the product mesh -/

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

structure Margins (μ ω ρ u ε : ℝ) (k : ℕ) : Prop where
  level : ρ ≤ μ
  floor : ρ ≤ 1/100
  edge : 2*u ≤ ρ
  rate : 0 < u
  price : 100*((k:ℝ)+1)*u ≤ ω
  ep : 0 < ε
  spent : 100*((k:ℝ)+1)*ε ≤ u

namespace Margins

theorem choose (hm : 0 < μ) (hw : 0 < ω) (k : ℕ) : ∃ ρ u ε : ℝ, Margins μ ω ρ u ε k := by
  let ρ := min μ (1/100)
  let A : ℝ := 100*((k:ℝ)+1)
  have ha : 0 < A := by unfold A;positivity
  have hp : 0 < ρ := by unfold ρ;positivity
  let u := min (ρ/2) (ω/A)
  have hu : 0 < u := by unfold u;positivity
  refine ⟨ρ,u,u/A,min_le_left ..,min_le_right ..,?_,hu,?_,by positivity,?_⟩
  · linarith [show u ≤ ρ/2 from min_le_left ..]
  · exact (mul_comm A u).le.trans ((le_div_iff₀ ha).mp (min_le_right ..))
  exact (mul_div_cancel₀ u ha.ne').le

variable (h₀ : Margins μ ω ρ u ε k)
include h₀
theorem tiny : 100*ε ≤ u := by nlinarith [h₀.ep,h₀.spent]
theorem eps (hw : ω ≤ 1/10^7) : ε ≤ 1/10^6 := by
  nlinarith [h₀.tiny,h₀.price,h₀.rate]

theorem flat : u ≤ 1/200 := by linarith [h₀.edge,h₀.floor]

theorem margin : 2*(k:ℝ)*ε+20*ε ≤ u/2 := by linarith [h₀.ep,h₀.spent,h₀.tiny]

theorem room : 3*u*k+2*u ≤ ω/5 := by nlinarith [h₀.price,h₀.rate]

end Margins

end
end
end Collisions.Transfer
