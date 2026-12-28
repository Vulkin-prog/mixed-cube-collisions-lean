module

public import MixedCube.StripSieve
public import MixedCube.DivisorLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One subpower allowance for all the local losses -/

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


structure Ambient (X ε : ℝ) : Prop where
  large : 64 ≤ X
  pos : 0 < ε
  small : ε ≤ 1/10^6
  scale : FreeNumerator.Scale (X^640) (X^ε)
  logs : Logs X (X^ε)

theorem ambient_eventually (he : 0 < ε) (hε : ε ≤ 1/10^6) :
    ∀ᶠ X : ℝ in atTop, Ambient X ε := by
  obtain ⟨C,hC,h⟩ := FreeNumerator.Scale.stretch 640 1 (by decide)
    (show 0 < ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (64:ℝ),
    eventually_rpow_dominates (64*C) (show ε/2 < ε by linarith)] with X hx h'
  have hl : 1 ≤ X := by linarith
  obtain ⟨L,hL,hb⟩ := h X (by linarith)
  rw [pow_one] at hb
  have hh : 64*L ≤ X^ε := by
    rw [mul_assoc] at h'
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans h'
  have hc : L ≤ X^ε := by linarith [hL.one]
  have hl' : 2*X ≤ X^640 := by
    refine le_trans (b:=X^2) ?_ (pow_le_pow_right₀ hl (by decide))
    nlinarith
  refine ⟨hx,he,hε,hL.increase hc,hl,hL.large.trans hc,?_⟩
  linarith [(Real.log_le_log (by linarith) hl').trans hL.log,hL.one]

namespace Ambient
variable (h₀ : Ambient X ε)
include h₀

theorem one : 1 ≤ X := by linarith [h₀.large]
theorem xp : 0 < X := zero_lt_one.trans_le h₀.one
theorem big : 10^6 ≤ X^ε := h₀.logs.extra (by norm_num)
theorem two : 2 ≤ X^ε := h₀.logs.extra (by norm_num)
theorem order (ht : t₁ ≤ t₂) : X^t₁ ≤ X^t₂ := Real.rpow_le_rpow_of_exponent_le h₀.one ht
theorem fix {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 2^20) : Cover X c ε := ⟨hc,h₀.logs.extra hu⟩
theorem c2 : Cover X 2 ε := h₀.fix (by norm_num) (by norm_num)
theorem c1 : Cover X 1 0 := ⟨(Real.rpow_zero X) ▸ (Real.rpow_nonneg h₀.xp.le (0:ℝ)),(Real.rpow_zero X).ge⟩
theorem unit : Cover X X 1 := ⟨h₀.xp.le,(Real.rpow_one X).ge⟩
theorem pow (t : ℝ) : Cover X (X^t) t := same h₀.xp t
theorem tau_bound (hi : (i:ℝ) ≤ X^20) : tau i ≤ X^ε :=
  h₀.scale.divisors (hi.trans (pow_le_pow_right₀ h₀.one (by decide)))
theorem tau_cover (hi : Cover X (i:ℝ) t₁) (ht : t₁ ≤ 20) : tau i ≤ X^ε := by
  apply h₀.tau_bound
  exact (hi.weaken h₀.one ht).le.trans_eq (by norm_cast)
theorem pair (hm : Cover X M t₁) (hn : Cover X N t₂) :
    Cover X (M+N) (max t₁ t₂ + ε) := by
  refine ⟨add_nonneg hm.nn hn.nn,?_⟩
  rw [Real.rpow_add h₀.xp]
  refine (add_le_add (hm.weaken h₀.one (le_max_left t₁ t₂)).le
    (hn.weaken h₀.one (le_max_right t₁ t₂)).le).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left h₀.two (Real.rpow_nonneg h₀.xp.le _)
end Ambient

end
end
end Collisions.Progressions
