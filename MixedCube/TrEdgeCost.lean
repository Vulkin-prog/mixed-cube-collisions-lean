module

public import MixedCube.TrGather
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Total error at movable product boundaries -/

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
variable {μ₀ η₀ ε₀ : ℝ}

theorem sum_edge (hx : Ambient X ε) (hy : 0 ≤ Y) (hu : Y ≤ X) (hh : 0 ≤ H) (ha : 0 ≤ A) :
    ∑ q ∈ upto Y, edgeCost H A q ≤ (1+(X^ε)^2)*((Y+H*X^ε)*A) := by
  have hp := hx.xp
  have ht (q : ℕ) (hq : q ∈ upto Y) :
      edgeCost H A q ≤ (1+(X^ε)^2)*((1+H/q)*A) := by
    have hu' := ((mem_upto hy).mp hq).2.trans hu
    have hl := hx.tau_bound (hu'.trans (le_self_pow₀ hx.one (by decide : (20:ℕ) ≠ 0)))
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (pow_le_pow_left₀ (by unfold tau;positivity) hl 2)) (by positivity)
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  simp only [div_eq_mul_inv,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (upto_card hy) (mul_le_mul_of_nonneg_left
      (hx.logs.harmonic (by linarith : Y ≤ 2*X)) hh)) ha) (by positivity)

namespace SetUp
variable (h₀ : SetUp X ε η μ ν ω z ρ u k)
include h₀
theorem all_edge : ∑ q ∈ upto (level X η), 2*edgeCost (X^(1-u)) ((X^ε)^(2*k)) q ≤
    X^(1-u/2) := by
  have hp := h₀.xp
  obtain ⟨hl,hu⟩ := level_range h₀.one h₀.lo h₀.hi
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_edge h₀.toAmbient (zero_le_one.trans hl) hu (by positivity : 0 ≤ X^(1-u))
      (by positivity : 0 ≤ (X^ε)^(2*k))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hz := h₀.pow ε
  have hs := h₀.pair h₀.c1 (hz.nat 2 hp)
  have ht := h₀.pair (h₀.pow (1/2+η)) ((h₀.pow (1-u)).mul hz hp)
  have hb := h₀.c2.mul (hs.mul (ht.mul (hz.nat (2*k) hp) hp) hp) hp
  exact (hb.weaken h₀.one (by
    push_cast
    rw [max_eq_right (by linarith [h₀.pos] : (0:ℝ) ≤ ε*2),max_eq_right (by
      linarith [h₀.pos,h₀.flat,h₀.hi])]
    linarith [h₀.pos,h₀.margin])).le
end SetUp

end
end
end Collisions.Transfer
