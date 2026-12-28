module

public import MixedCube.BoxZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Room for the whole denominator at the original square root -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}


structure CentralPlan (θ δ ρ ω : ℝ) : Prop where
  lower : 0 < ρ
  upper : ρ < 1/2
  gap : θ < δ
  width : δ < ρ/9600
  height : ω ≤ (1-2*ρ)/10^16

def allowance (ρ : ℝ) := (1-2*ρ)/(2*10^13)

structure Middle (X ε δ ω M N s : ℝ) : Prop where
  left : 1/2 ≤ s
  right : s ≤ 1/2+δ
  m : Between X M (s-2*ε) (s+2*ε+ω)
  n : Between X N (1-s-ε) (1-s+ε)

theorem Near.middle (h₁ : Near X ε t₁ U) (h₂ : Near X ε t₂ V)
    (hx : Ambient X ε) (hn : Near X ε (1-(t₁+t₂)) N)
    (hl : 1/2 ≤ t₁+t₂) (hr : t₁+t₂ ≤ 1/2+δ) (hs : Small (X^ω) a b₀) :
    Middle X ε δ ω (b₀*(U*V)) N (t₁+t₂) := by
  have hb := hx.factor (by exact_mod_cast hs.2.2.1 : (1:ℝ) ≤ b₀) hs.2.2.2
  refine ⟨hl,hr,(hb.mul (Between.mul h₁ h₂ hx.xp) hx.xp).widen hx.one (by linarith)
    (by linarith),hn⟩

theorem CentralPlan.delta (h : CentralPlan θ δ ρ ω) : δ ≤ 1/10000 := by
  linarith [h.width,h.upper]

theorem CentralPlan.budget (h : CentralPlan θ δ ρ ω) : 100*ω ≤ allowance ρ := by
  unfold allowance
  linarith [h.height,h.upper]

theorem CentralPlan.qmin (h : CentralPlan θ δ ρ ω) :
    1/2*(1-(1-2*ρ)/460800) ≤ 1/2-30*ω := by linarith [h.height,h.upper]

theorem Middle.large (h : Middle X ε δ ω M N t₁) (hx : Ambient X ε)
    (hp : CentralPlan θ δ ρ ω) (ho : ω ≤ 1/10^7) :
    Between X M (49/100) (51/100) :=
  h.m.widen hx.one (by linarith [h.left,hx.small]) (by linarith [h.right,hx.small,hp.delta])

theorem Middle.cutoff (h : Middle X ε δ ω M N t₁) (hx : Ambient X ε)
    (hp : CentralPlan θ δ ρ ω) (ho : ω ≤ 1/10^7) :
    Between X (M^(1/2400:ℝ)) (1/5000) (1/10) :=
  ((h.large hx hp ho).real (by norm_num : (0:ℝ) ≤ 1/2400) hx.xp).widen hx.one
    (by norm_num) (by norm_num)

theorem Middle.side (h : Middle X ε δ ω M N t₁) (hx : Ambient X ε)
    (hp : CentralPlan θ δ ρ ω) (ho : ω ≤ 1/10^7) (ht : 16/100 ≤ t₂)
    (hu : Near X ε t₂ U) : M^(2/15:ℝ) ≤ U :=
  hx.high ((h.large hx hp ho).high.real (by norm_num) hx.xp) hu.low (by linarith [hx.small])

end
end
end Collisions.Progressions
