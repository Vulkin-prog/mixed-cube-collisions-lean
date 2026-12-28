module

public import MixedCube.PacketMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Propagating the determinant estimate through the last two squares -/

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

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem second_gain [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (hb : Budget (w.Y^2) w.x) :
    ‖∑ z ∈ live w G R, doubled (Row.value F) z‖ ≤ w.V₀ G / w.A^7 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.vpos
  apply le_of_sq_le_sq _ (by positivity)
  refine (h₀.third_square h₇.control).trans ((mul_le_mul_of_nonneg_left
    (h₀.third_gain h₇ hb) (by positivity)).trans ?_)
  have ha : 3*w.x^13 ≤ w.A^2 := by
    calc
      _ ≤ w.x*w.x^13 := by gcongr;linarith [w.large]
      _ = w.x^14 := by ring
      _ ≤ w.A := w.small (by decide)
      _ ≤ _ := le_self_pow₀ w.aone (by decide)
  calc
    _ = 3*w.x^13*(w.V₀ G)^2/w.A^16 := by
      unfold Stage.M Stage.A₀ Stage.V₀ Second.V₀
      field_simp
    _ ≤ w.A^2*(w.V₀ G)^2/w.A^16 := by gcongr
    _ = _ := by field_simp

theorem block_gain [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (hb : Budget (w.Y^2) w.x)
    (hγ : ∀ q, ‖γ q‖ ≤ 1) :
    ‖∑ o ∈ part w G R, firstWeight w F γ o‖ ≤ w.W₀ / w.A^3 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.vpos
  have hw := w.Wpos
  apply le_of_sq_le_sq _ (by positivity)
  refine (h₀.trimmed h₇.control hγ).trans ?_
  have h₁ : w.V₀ G / w.A^16 ≤ w.V₀ G / w.A^7 := by gcongr;exact w.aone;norm_num
  have h₂ : 2*w.x ≤ w.A := by
    calc
      _ ≤ w.x*w.x := by gcongr;linarith [w.large]
      _ = w.x^2 := (sq _).symm
      _ ≤ _ := w.small (by decide)
  have := show 0 < secondPrice w G by unfold secondPrice;positivity
  calc
    _ ≤ secondPrice w G * (w.V₀ G/w.A^7 + w.V₀ G/w.A^7) := by
      gcongr;exact h₀.second_gain h₇ hb
    _ = 2*w.x*w.W₀^2 / w.A^7 := by
      unfold secondPrice Stage.Q Stage.W₀ Stage.V₀ Second.V₀
      field_simp
      ring
    _ ≤ w.A*w.W₀^2 / w.A^7 := by gcongr
    _ = _ := by field_simp
end Band

end
end
end Collisions.Bilinear
