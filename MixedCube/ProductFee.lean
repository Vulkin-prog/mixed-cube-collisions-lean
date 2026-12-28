module

public import MixedCube.ProductQuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Saving a power throughout the common sieve range -/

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


theorem Balanced.fee (h : Balanced P X ε) (hx : Ambient X ε) (hq : 0 < Q) (hQ : Q ≤ X)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1/10^5) (hw : X^σ ≤ W) (hd : 1 ≤ D)
    (hd' : D ≤ X^(1/2-σ-4*ε)) :
    Progressions.fee P Q W D ≤ X^(1+24*ε-σ) := by
  obtain ⟨P₁,P₂,t,rfl,hl,hr,h₁,h₂⟩ := h
  have hp := hx.xp
  refine ((group_space hx hl hr hs' hw hd hd' hs).sieve hx.logs hq hQ h₁ h₂
    (by positivity)).trans ?_
  have h₃ := ((hx.fix (c:=6) (by norm_num) (by norm_num)).mul ((hx.pow ε).nat 7 hp) hp).mul
    ((hx.pow (3*ε)).nat 2 hp) hp
  have h₄ := ((h₃.mul (hx.pow (t+4*ε)) hp).mul (hx.pow (1-t+4*ε)) hp).div
    (le_refl (X^σ)) hp
  exact ((((hx.pow ε).nat 2 hp).mul h₄ hp).weaken hx.one (by push_cast;linarith)).le

theorem Balanced.small_q (h : Balanced P X ε) (hx : Ambient X ε) (hq : 0 < Q)
    (hQ : Q ≤ X^(1/2-25*ω)) (ho : 100*ε ≤ ω) (ho' : ω ≤ 1/10^7)
    (hw : X^(20*ω) ≤ W) (U : ℝ) :
    cost P U W Q ≤ X^(1-19*ω) := by
  have hp := hx.xp
  have he := hx.pos
  have hc : Cover X Q (1/2-25*ω) := ⟨hq.le,hQ⟩
  have hd : 2*Q ≤ X^(1/2-20*ω-4*ε) := ((hx.c2.mul hc hp).weaken hx.one (by linarith)).le
  by_cases hh : 1 ≤ 2*Q
  · exact (price_from_fee P U W hq.le).trans ((h.fee hx hq (hx.top hc (by linarith))
      (by linarith) (by linarith) hw hh hd).trans (hx.order (by linarith)))
  have hem : box Q = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun q hq' => ?_
    exact hh ((show (1:ℝ) ≤ q by exact_mod_cast in_box hq').trans ((inside hq.le).mp hq').2)
  rw [cost,hem,sum_empty]
  positivity

theorem Balanced.adjust (h : Balanced P X ε) (hx : Ambient X ε) (hq : 0 < Q)
    (hQ : Q ≤ X) (ho : 100*ε ≤ ω) (ho' : ω ≤ 1/10^7)
    (hw : X^(20*ω) ≤ W) (hd : W ≤ D) (hd' : D ≤ X^(1/10:ℝ))
    (h' : ∑ q ∈ box Q, common P a b₀ D q ≤ X^(1-12*ω)) :
    ∑ q ∈ box Q, common P a b₀ W q ≤ X^(1-11*ω) := by
  have he := hx.pos
  have hp := hx.xp
  have hl := (Real.one_le_rpow hx.one (by linarith : 0 ≤ 20*ω)).trans (hw.trans hd)
  have ht := h.fee hx hq hQ (by linarith) (by linarith) hw hl
    (hd'.trans (hx.order (by linarith [hx.small])))
  refine (common_move P hd a b₀ Q).trans ((add_le_add h' ht).trans ?_)
  exact ((hx.pair (hx.pow _) (hx.pow _)).weaken hx.one
    (by rw [← max_add_add_right]; exact max_le (by linarith) (by linarith))).le

end
end
end Collisions.Progressions
