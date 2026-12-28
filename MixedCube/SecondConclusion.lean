module

public import MixedCube.LiveMember
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The count of all surviving pairs and the complete cost of the deletions -/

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


theorem price_count : 642453120*w.x^11*w.x^2*(1+J/R) ≤ w.x^1000*w.A^3 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : 1+J/R ≤ w.x^6*w.A^3 := by
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 5) w.xone)
      (one_le_pow₀ (n := 3) w.aone)
    linarith [h₀.slope,mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x)
      (show 0 ≤ w.x^5*w.A^3 by positivity)]
  calc
    _ ≤ w.x*w.x^11*w.x^2*(w.x^6*w.A^3) := by
      gcongr ?_ * _ * _ * ?_
      · linarith [w.large]
    _ = w.x^20*w.A^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (w.mono (by decide)) (by positivity)

theorem count : census w G R := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hb : Second.Bin w.x G w.L R J (w.Y*w.T/G) :=
    ⟨h₀.scales w.xone,h₀.one_level,h₀.slope_low,w.hyperbola⟩
  let I := (live w G R).image (encode w)
  have hi (i) (hi : i ∈ I) : Second.Member w.Y w.x G w.L R J (w.Y*w.T/G) w.a i := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (live_iff.mp hz).member h₀
  unfold census
  rw [← card_image_of_injOn (encode_inj w G R)]
  refine (Second.finite_V hb w.budget w.tp h₀.step rfl hi).trans ?_
  have hv := h₀.vpos
  refine (mul_le_mul_of_nonneg_right h₀.price_count
    (by positivity : 0 ≤ w.V₀ G*G)).trans_eq ?_
  unfold allowance;ring

theorem deletion :
    ((dropped w G R).card:ℝ) ≤ w.V₀ G/w.A^16 := h₀.discard h₀.count

theorem trimmed (hf : Controlled w F) (hγ : ∀ q, ‖γ q‖ ≤ 1) :
    ‖∑ o ∈ part w G R, firstWeight w F γ o‖^2 ≤
      secondPrice w G * (w.V₀ G / w.A^16 +
        ‖∑ z ∈ live w G R, doubled (Row.value F) z‖) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (h₀.square hγ F).trans (mul_le_mul_of_nonneg_left ?_
    (by unfold secondPrice;positivity))
  refine trim (filter_subset _ _) _ ?_ h₀.deletion
  intro z _
  rw [doubled,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (value_le hf _)).trans (value_le hf _)

end Band

end
end
end Collisions.Bilinear
