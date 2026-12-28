module

public import MixedCube.BoxZone
public import KloostermanComplements.BoxClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Using the whole box comparison without restrictions on the three sides -/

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


def Compares (X ε : ℝ) := ∃ C, 0 < C ∧ C ≤ X^ε ∧ RoughBox.Comparison C

theorem three_scale (h : Zone X ε θ ω W Q) :
    ∃ B : ℕ, 2 ≤ B ∧ 8*X ≤ B ∧
      2*Q ≤ (B:ℝ)^(101/200:ℝ) ∧ (B:ℝ) ≤ X^(1+ε) := by
  let B := ⌊X^(1+ε)⌋₊
  have hp := h.xp
  have hb : 8*X ≤ (B:ℝ) := by
    have hh := Nat.lt_floor_add_one (X^(1+ε))
    rw [Real.rpow_add hp,Real.rpow_one] at hh
    have ha := mul_le_mul_of_nonneg_left h.big hp.le
    unfold B
    rw [Real.rpow_add hp,Real.rpow_one]
    linarith [h.large]
  have hx : X ≤ (B:ℝ) := by linarith
  refine ⟨B,by exact_mod_cast (show (2:ℝ) ≤ B by linarith [h.large]),hb,?_,
    Nat.floor_le (by positivity)⟩
  refine le_trans ?_ (Real.rpow_le_rpow hp.le hx (by norm_num : (0:ℝ) ≤ 101/200))
  exact ((h.c2.mul ⟨h.qpos.le,h.qlevel⟩ hp).weaken h.one (by linarith [h.level,h.small])).le

theorem three_loss (h : Zone X ε θ ω W Q) (hc : 0 < C) (hc' : C ≤ X^ε) (hb : B ≤ X^(1+ε))
    (hb' : 0 ≤ B) (hi : (I.card:ℝ) ≤ X^(1/1000:ℝ)) :
    (X^ε)^2 * (2*Q*(I.card*(X^ε*(C*B^(493/1000:ℝ))))) ≤ X^(1-ω/3) := by
  have hp := h.xp
  have he := (h.pow ε).mul ((show Cover X C ε from ⟨hc.le,hc'⟩).mul
    ((show Cover X B (1+ε) from ⟨hb',hb⟩).real (by norm_num : (0:ℝ) ≤ 493/1000) hp) hp) hp
  have hh := (h.c2.mul ⟨h.qpos.le,h.qlevel⟩ hp).mul
    ((show Cover X (I.card:ℝ) (1/1000) from ⟨by positivity,hi⟩).mul he hp) hp
  exact ((((h.pow ε).nat 2 hp).mul hh hp).weaken h.one
    (by push_cast;linarith [h.level,h.small,h.smallHeight])).le

theorem segment_bounds (hM : 0 ≤ M) (hj : Segment M J) :
    ∃ l u : ℕ, J = Ioc l u ∧ (u:ℝ) ≤ 2*M := by
  rcases J.eq_empty_or_nonempty with h|h
  · exact ⟨0,0,by simp [h],by simp [hM]⟩
  let a := J.min' h
  let b := J.max' h
  have ha : a ∈ J := min'_mem J h
  have hb : b ∈ J := max'_mem J h
  have hp := in_box (hj.sub ha)
  refine ⟨a-1,b,?_,((inside hM).mp (hj.sub hb)).2⟩
  ext i
  rw [mem_Ioc]
  exact ⟨fun hi => ⟨by have : a ≤ i := min'_le J i hi;omega,le_max' J i hi⟩,
    fun hi => hj.between a ha b hb i (by omega) hi.2⟩

end
end
end Collisions.Progressions
