module

public import MixedCube.BoxZone
public import FreeNumerator.BoxRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A free interval with an independent, possibly very small, complementary product -/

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


theorem long_matching (hx : Ambient X ε) (hf : 495/1000 ≤ t₁)
    (hm : M = X^t₁) (hn : Near X ε (1-t₁) N) (hn' : 1/2 ≤ N) :
    FreeNumerator.HB.Match (M*N) (494/1000) M N ∧
    Between X (M*N) (1-ε) (1+ε) := by
  subst M
  have hp := hx.xp
  have hs : Between X (X^t₁*N) (1-ε) (1+ε) :=
    ((Between.id hp t₁).mul hn hp).widen hx.one (by linarith) (by linarith)
  refine ⟨⟨?_,hn',?_,?_⟩,hs⟩
  · exact (hs.high.real (by norm_num) hp).le.trans (hx.order (by linarith [hx.small]))
  all_goals linarith [hs.pos hp]

theorem long_volume (h : Zone X ε θ ω W Q) (hx : Between X x (1-ε) (1+ε)) :
    64 ≤ x ∧ 4 ≤ x^(1/10000:ℝ) ∧ FreeNumerator.Scale (x^320) (X^ε) ∧
      2*Q ≤ x^(501/1000:ℝ) := by
  have hp := h.xp
  have he := h.small
  have hx' : 64 ≤ x := (h.logs.extra (by norm_num : (64:ℝ) ≤ 2^20)).trans
    (h.toAmbient.low hx.low (by linarith))
  refine ⟨hx',?_,h.scale.mono ?_ ?_,?_⟩
  · exact (h.logs.extra (by norm_num : (4:ℝ) ≤ 2^20)).trans
      (h.toAmbient.low (below_power hx.low (by norm_num) hp) (by linarith))
  · exact le_trans (by linarith : 2 ≤ x) (le_self_pow₀ (by linarith) (by decide))
  · rw [← Real.rpow_natCast X 640]
    exact ((hx.high.nat 320 hp).weaken h.one (by push_cast;linarith)).le
  exact h.high (h.c2.mul ⟨h.qpos.le,h.qlevel⟩ hp) (below_power hx.low (by norm_num) hp)
    (by linarith [h.level])

theorem long_loss (hx : Ambient X ε) (hu : Between X x (1-ε) (1+ε)) :
    (X^ε)^2*(2*X^ε*((X^ε)^28*x^(1-1/1000:ℝ))) ≤ X^(1-1/2000:ℝ) := by
  have hp := hx.xp
  have h := hx.pow ε
  have h₁ := (h.nat 28 hp).mul (hu.high.real (by norm_num : (0:ℝ) ≤ 1-1/1000) hp) hp
  exact (((h.nat 2 hp).mul ((hx.c2.mul h hp).mul h₁ hp) hp).weaken hx.one
    (by push_cast;linarith [hx.small])).le

end
end
end Collisions.Progressions
