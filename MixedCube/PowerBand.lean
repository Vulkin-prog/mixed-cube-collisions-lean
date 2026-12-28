module

public import MixedCube.Ambient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Keeping the slack in dyadic scales independent of the savings -/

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


structure Between (X M α β : ℝ) : Prop where
  low : X^α ≤ M
  high : Cover X M β

namespace Between

theorem id (hp : 0 < X) (t : ℝ) : Between X (X^t) t t := ⟨le_rfl,same hp _⟩
theorem pos (h : Between X M α β) (hp : 0 < X) : 0 < M :=
  (Real.rpow_pos_of_pos hp _).trans_le h.low
theorem one (h : Between X M α β) (hp : 1 ≤ X) (ha : 0 ≤ α) : 1 ≤ M :=
  (Real.one_le_rpow hp ha).trans h.low
theorem widen (h : Between X M α β) (hp : 1 ≤ X) (hl : t₁ ≤ α) (hr : β ≤ t₂) :
    Between X M t₁ t₂ := ⟨(Real.rpow_le_rpow_of_exponent_le hp hl).trans h.low,h.high.weaken hp hr⟩
theorem mul (h : Between X M α β) (h' : Between X N t₁ t₂) (hx : 0 < X) :
    Between X (M*N) (α+t₁) (β+t₂) := by
  refine ⟨?_,h.high.mul h'.high hx⟩
  rw [Real.rpow_add hx]
  exact mul_le_mul h.low h'.low (by positivity) h.high.nn
theorem real (h : Between X M α β) (hs : 0 ≤ t₁) (hx : 0 < X) :
    Between X (M^t₁) (α*t₁) (β*t₁) :=
  ⟨below_power h.low hs hx,h.high.real hs hx⟩
theorem in_range (h : Between X M α β) (hx : Ambient X ε) (hl : ε ≤ α) (hr : β ≤ 1) :
    2 ≤ M ∧ M ≤ X := by
  have he := h.widen hx.one hl hr
  exact ⟨hx.two.trans he.low,he.high.le.trans_eq (Real.rpow_one X)⟩

end Between

theorem Ambient.half (hx : Ambient X ε) (hm : X^t₁ ≤ 2*M) : X^(t₁-ε) ≤ M := by
  rw [Real.rpow_sub hx.xp,div_le_iff₀ (Real.rpow_pos_of_pos hx.xp _)]
  have hp := Real.rpow_pos_of_pos hx.xp t₁
  exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_right hx.two (show 0 ≤ M by linarith)])

theorem Ambient.low (hx : Ambient X ε) (hm : X^t₁ ≤ M) (h : t₂ ≤ t₁) : X^t₂ ≤ M :=
  (hx.order h).trans hm

theorem Ambient.factor (_hx : Ambient X ε) (ha : 1 ≤ A) (hb : A ≤ X^ω) :
    Between X A 0 ω :=
  ⟨by simpa using ha,zero_le_one.trans ha,hb⟩

theorem Ambient.top (hx : Ambient X ε) (ht : Cover X A t₁) (hs : t₁ ≤ 1) :
    A ≤ X := (ht.weaken hx.one hs).le.trans_eq (Real.rpow_one X)

theorem Ambient.high (hx : Ambient X ε) (hi : Cover X A t₁) (hj : X^t₂ ≤ B) (h : t₁ ≤ t₂) :
    A ≤ B := (hi.weaken hx.one h).le.trans hj

theorem Ambient.tau_box (hx : Ambient X ε) (hq : 0 ≤ Q) (hQ : Q ≤ X) :
    ∀ q ∈ box Q, tau q ≤ X^ε := by
  intro q hq'
  apply hx.tau_bound
  refine ((inside hq).mp hq').2.trans (le_trans ?_ (pow_le_pow_right₀ hx.one
    (by decide : 2 ≤ 20)))
  nlinarith [hx.large]

end
end
end Collisions.Progressions
