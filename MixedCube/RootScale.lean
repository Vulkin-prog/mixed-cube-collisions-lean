module

public import MixedCube.CentralCommon
public import MixedCube.CentralProfileBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Central estimates at the original square root for all denominators at once -/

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

open Collisions.Projection (Frame low saved Ready loss ready)
open Collisions.Bilinear (Target Sizes below radius improved)


def Prepared (X ρ : ℝ) := Ready ρ (X^(1/2:ℝ)) (X^allowance ρ)

theorem prepared (hl : 0 < ρ) (hr : ρ < 1/2) :
    ∀ᶠ X : ℝ in atTop, Prepared X ρ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/2)).eventually (ready hl hr)] with X hx h
  have he : X^allowance ρ = (X^(1/2:ℝ))^loss ρ := by
    rw [← Real.rpow_mul hx.le]
    congr 1
    unfold allowance loss Bilinear.room
    ring
  rwa [Prepared,he]

theorem Middle.frame (h₁ : Middle X ε δ ω M N t₁) (hr : Inner X ε θ ω W Q)
    (h₂ : CentralPlan θ δ ρ ω) (hy : Prepared X ρ) :
    Frame ρ (X^(1/2:ℝ)) (X^allowance ρ) M N Q := by
  have hp := hr.xp
  have he : (X^(1/2:ℝ))^2 = X := by rw [← Real.rpow_mul_natCast hp.le];norm_num
  have hv := h₁.volume hr h₂
  have hs := h₁.scales hr h₂
  have hq := Middle.modulus hr h₂
  refine ⟨hy,hy.logs.one,h₁.m.pos hp,h₁.n.pos hp,hr.qpos,?_,?_,hs.1,?_,?_,?_⟩
  · rw [he];exact hv.1
  · rw [he];exact hv.2
  · rw [← Real.rpow_mul hp.le];exact hs.2
  · rw [← Real.rpow_mul hp.le];exact hq.1
  rw [← Real.rpow_mul hp.le];exact hq.2

theorem Middle.estimate (h₁ : Middle X ε δ ω (b₀*(U*V)) N t₁)
    (hr : Inner X ε θ ω W Q) (h₂ : CentralPlan θ δ ρ ω) (hy : Prepared X ρ)
    (hs : Small (X^ω) a b₀) (hU : Near X ε t₂ U) (hV : Near X ε t₃ V)
    (hl : 16/100 ≤ t₂) (hr' : 16/100 ≤ t₃)
    (hu : Point U (X^ε) u) (hv : Point V (X^ε) v) (hg : Point N (X^ε) G) :
    ∑ q ∈ box Q, common (triangular U V N u v G) a b₀ (low (b₀*(U*V))) q ≤
      X^(1-12*ω) := by
  have hp := hr.xp
  have hh : X^ε ≤ X^allowance ρ := hr.order (by linarith [hr.height,hr.pos,h₂.budget])
  have ha := (h₁.side hr.toAmbient h₂ hr.smallHeight hl hU).trans
    (le_mul_of_one_le_left hU.high.nn (by exact_mod_cast hs.2.2.1 : (1:ℝ) ≤ b₀))
  have hb := h₁.side hr.toAmbient h₂ hr.smallHeight hr' hV
  refine (central_common (h₁.frame hr h₂ hy) hs.2.2.1 hU.high.nn ha hb
    (hu.mono hh) (hv.mono hh) (hg.mono hh) (h₁.target hr h₂ hs)).trans ?_
  rw [Projection.saved,← Real.rpow_mul hp.le]
  exact Middle.saved hr h₂

end
end
end Collisions.Progressions
