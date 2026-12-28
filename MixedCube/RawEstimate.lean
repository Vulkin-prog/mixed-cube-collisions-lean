module

public import MixedCube.StageChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Proposition 6.2 with a larger admissible exponent -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

variable {B₀ : ℝ}

theorem Season.raw_bound [Fact p₀.Prime] (h₀ : Season ρ Y) (hc : B₀ ≤ Y^room ρ)
    (hs : Sizes ρ Y B₀ M N Q) (ha : Target B₀ M N a)
    (hf : ∀ m ∈ dyad M, F m = F₀ m) (hu : ∀ z, ‖F₀ z‖ ≤ 1)
    (hl : 10*M < (p₀:ℝ)) (hh : (p₀:ℝ) ≤ B₀*M)
    (hg : gowersNorm 3 F₀ ≤ Y^(6*room ρ-1/480)) (hξ : ∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) :
    raw M N Q a F ξ ≤ Y^(2-improved ρ) := by
  let w := h₀.choose hc hs ha
  have hm : w.M = M := mul_div_cancel₀ _ h₀.pos.ne'
  have hq : w.Q = Q := mul_div_cancel₀ _ h₀.pos.ne'
  have hx : (p₀:ℝ) ≤ w.x^10*w.M := by
    rw [hm]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (hc.trans (le_self_pow₀ w.xone (by decide))) hs.m.le)
  have he : Y^(6*room ρ-1/480) = w.x^6/w.L^10 := by
    change _ = (Y^room ρ)^6/(Y^(1/4800:ℝ))^10
    rw [← Real.rpow_mul_natCast h₀.pos.le,← Real.rpow_mul_natCast h₀.pos.le,← Real.rpow_sub h₀.pos]
    congr 1
    norm_num
    ring
  have hp := finite_raw (w := w) (F := F) (by rwa [hm] : ∀ m ∈ dyad w.M, F m = F₀ m)
    hu (by rwa [hm]) hx (hg.trans_eq he) h₀.extra hξ
  rw [hm,hq] at hp
  have := h₀.pos
  exact le_of_sq_le_sq (hp.trans h₀.rate) (by positivity)

/-- A single threshold, independent of both coefficient sequences, the prime
and the right hand side. The cyclic extension may have arbitrary values off the dyad. -/
theorem proposition_6_2 (hp : 0 < ρ) (hr : ρ < 1/2) (B : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q : ℝ} {a : ℤ} {p : ℕ} [Fact p.Prime] {F ξ : ℤ → ℂ}
      {f : ZMod p → ℂ}, Sizes ρ Y B M N Q → Target B M N a →
      (∀ m ∈ dyad M, F m = f m) → (∀ z, ‖f z‖ ≤ 1) →
      10*M < (p:ℝ) → (p:ℝ) ≤ B*M → gowersNorm 3 f ≤ Y^(-(1/480):ℝ) →
      (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
      raw M N Q a F ξ ≤ Y^(2-improved ρ) := by
  filter_upwards [season_eventually hp hr,
    (tendsto_rpow_atTop (room_pos hr)).eventually (eventually_ge_atTop B)] with Y h₀ hc
  intro M N Q a p _ F ξ f hs ha hf hu hl hh hg hξ
  exact h₀.raw_bound hc hs ha hf hu hl hh
    (hg.trans (Real.rpow_le_rpow_of_exponent_le h₀.one (by linarith [room_pos hr]))) hξ

end
end
end Collisions.Bilinear
