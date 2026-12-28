module

public import MixedCube.ProductScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The cost of a combined group and its available sieve range -/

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


theorem Balanced.strip (h : Balanced P X ε) (hx : Ambient X ε) :
    Strip P 0 (X^(1+8*ε)) (X^(7*ε)) := by
  obtain ⟨P₁,P₂,t,rfl,hl,hr,h₁,h₂⟩ := h
  have hp := hx.xp
  have hτ (n : ℕ) (hn : (n:ℝ) ≤ X^(t+4*ε)*X^(1-t+4*ε)) : tau n ≤ X^ε :=
    hx.tau_cover ⟨by positivity,hn.trans ((hx.pow _).mul (hx.pow _) hp).le⟩
      (by linarith [hx.small])
  have hs := Strip.mul h₁ h₂ (by positivity) (by positivity) (by positivity) (by positivity) hτ
  refine hs.enlarge (by positivity) ?_ ?_ <;>
    simp only [← Real.rpow_add hp] <;> apply hx.order <;> linarith

theorem group_space (hx : Ambient X ε) (ht : 1/5000 ≤ t₁) (ht' : t₁ ≤ 1-1/5000)
    (hs : σ ≤ 1/10^5) (hw : X^σ ≤ W) (hd : 1 ≤ D)
    (hd' : D ≤ X^(1/2-σ-4*ε)) (hs' : 0 ≤ σ) :
    Space X (X^(t₁-2*ε)) (X^(t₁+4*ε)) (X^(1-t₁-2*ε)) (X^(1-t₁+4*ε)) (X^σ) W D := by
  have hp := hx.xp
  have he := hx.pos
  have he' := hx.small
  have hb (t : ℝ) (hl : t ≤ 1) : X^t ≤ 2*X :=
    (hx.top (hx.pow _) hl).trans (by linarith)
  have hc : Cover X D (1/2-σ-4*ε) := ⟨zero_le_one.trans hd,hd'⟩
  have hh (t : ℝ) : X^(t-3*ε) ≤ X^(t-2*ε)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (((hx.pow _).mul hx.c2 hp).weaken hx.one (by linarith)).le
  refine ⟨hx.two.trans (hx.order (by linarith)),hx.two.trans (hx.order (by linarith)),
    hx.order (by linarith),hx.order (by linarith),hb _ (by linarith),hb _ (by linarith),
    hd,hd'.trans (hb _ (by linarith)),by positivity,hw,?_,?_,?_⟩
  · exact hx.high ((hx.pow σ).nat 2 hp) (hh t₁) (by push_cast;linarith)
  · exact hx.high ((hx.pow σ).nat 2 hp) (hh (1-t₁)) (by push_cast;linarith)
  have hl := (Between.mul (X:=X)
    (show Between X (X^(t₁-2*ε)/2) (t₁-3*ε) (t₁-2*ε) from
      ⟨hh t₁,by positivity,div_le_self (by positivity) (by norm_num)⟩)
    (show Between X (X^(1-t₁-2*ε)/2) (1-t₁-3*ε) (1-t₁-2*ε) from
      ⟨hh _,by positivity,div_le_self (by positivity) (by norm_num)⟩) hp).low
  exact hx.high (((hx.pow σ).mul hc hp).nat 2 hp) hl (by push_cast;linarith)

end
end
end Collisions.Progressions
