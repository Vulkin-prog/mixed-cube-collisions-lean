module

public import MixedCube.TrSmallOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The sum over moduli for large shifts and the resulting uniform bound -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

namespace Slack
variable (h : Slack X ε η θ γ σ C ρ j)
include h

theorem scale_coarse (hd : d ∈ upto (level X η)) (hu : X^(16*ρ) ≤ (b:ℝ)) :
    (1+(X^ε)^2)*((level X η/d+X/d/b*X^ε)*(X^ε)^(2*j)) ≤ X^(1-12*ρ)/d := by
  have hp := h.xp
  have hd' := (h.level_div hd).1
  have hb : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hu
  have he : (1+(X^ε)^2)*((level X η/d+X/d/b*X^ε)*(X^ε)^(2*j)) * d =
      (1+(X^ε)^2)*((level X η+X/b*X^ε)*(X^ε)^(2*j)) := by
    field_simp
  rw [le_div_iff₀ (by positivity),he]
  have hz := h.pow ε
  have ha := h.pair h.c1 (hz.nat 2 hp)
  have hc := h.pair (h.pow (1/2+η)) ((h.unit.div hu hp).mul hz hp)
  refine ((ha.mul (hc.mul (hz.nat (2*j) hp) hp) hp).weaken h.one ?_).le
  push_cast
  rw [max_eq_right (by linarith [h.pos] : (0:ℝ) ≤ ε*2),max_eq_right
    (by linarith [h.eta,h.pos,h.tiny])]
  linarith [h.ep,h.cost,h.gain,h.pos]

theorem large_control (hd : d ∈ upto (level X η)) (hb : 0 < b) (hu : X^(16*ρ) ≤ (b:ℝ)) :
    Control X (level X η/d) (X^ρ) (X^(1-12*ρ)/d) (scaled j d b) := by
  have hp := h.xp
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (h.level_div hd).1
  have hy : 0 ≤ level X η := zero_le_one.trans h.span_level.1
  have hY := (div_le_self hy hd₁).trans h.span_level.2
  have ht := (div_le_self (by positivity : 0 ≤ X/d) (by exact_mod_cast hb : (1:ℝ) ≤ b)).trans
    (div_le_self hp.le hd₁)
  exact ((trivial_control h.toAmbient (by positivity) hY (by positivity) ht j
    ((b:ℝ)*X^ρ)).mono le_rfl (h.scale_coarse hd hu)).by_division hb (by positivity)

theorem one_shift (hd : d ∈ upto (level X η)) (b : ℕ) (hb : 0 < b) :
    Control X (level X η/d) (X^ρ) (X^(1-12*ρ)/d) (scaled j d b) :=
  (le_total (b:ℝ) (X^(16*ρ))).elim (h.small_control hd hb) (h.large_control hd hb)

end Slack

end
end
end Collisions.Transfer
