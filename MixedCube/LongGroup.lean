module

public import MixedCube.LongProfile
public import MixedCube.LongBudget
public import MixedCube.DyadicGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The long side of Proposition 14.1 at every conductor cutoff -/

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


theorem long_dyad (h : Zone X ε θ ω W Q) (hf : 495/1000 ≤ t₁)
    (hj : Segment (X^t₁) J) (hn : Near X ε (1-t₁) N) (hg : Point N (X^ε) G) :
    cost (freePair N G J) (X^ω) W Q ≤ X^(1-1/2000:ℝ) := by
  have hp := h.xp
  by_cases hn' : 1/2 ≤ N
  · obtain ⟨hm,hx⟩ := long_matching h.toAmbient hf rfl hn hn'
    obtain ⟨hl,hh,hs,hq⟩ := long_volume h hx
    have hw := (Real.one_le_rpow h.one (by linarith [h.positive] : 0 ≤ 30*ω)).trans h.low
    exact ((long_all (long_setup hl hh hs) hm h.qpos.le hq hj (Real.rpow_pos_of_pos hp _)
      hg hw (h.tau_box h.qpos.le h.max)).cost _).trans (long_loss h.toAmbient hx)
  have he : box N = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast in_box hi
    linarith [((inside hn.high.nn).mp hi).2]
  refine (cost_absolute h.qpos.le (le_refl (0:ℝ)) ?_).trans (by rw [mul_zero];positivity)
  intro q _ c _
  simp [error,freePair,combine_apply,onSet_apply,he]

theorem long_group (h : Zone X ε θ ω W Q) (hf : 495/1000 ≤ t₁) (hj : Segment (X^t₁) J)
    (p : GroupAt P X ε (1-t₁)) :
    cost (combine P (onSet J 1)) (X^ω) W Q ≤ X^(1-ω/3) := by
  have hp := h.xp
  refine (p.left h.toAmbient (B:=X^(1-1/2000:ℝ)) (by positivity)
    (fun _ hn _ hg => long_dyad h hf hj hn hg)).trans ?_
  rw [← Real.rpow_add hp]
  exact h.order (by linarith [h.small,h.smallHeight])

end
end
end Collisions.Progressions
