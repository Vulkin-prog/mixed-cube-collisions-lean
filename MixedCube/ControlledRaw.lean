module

public import MixedCube.BackwardSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Completing the amplification for a function with bounded common divisors -/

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

theorem first_gain [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (hb : Budget (w.Y^2) w.x)
    (hγ : ∀ q, ‖γ q‖ ≤ 1) :
    ‖∑ e ∈ firstPairs w, doubled (signalA F γ) e‖ ≤ w.x^6*w.W₀ / w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := w.Wpos
  refine (second_trim h₇.control hγ).trans ?_
  have h₁ : ‖∑ o ∈ keptRows w, firstWeight w F γ o‖ ≤ w.x^2*(w.W₀/w.A^3) := by
    refine norm_choices (block_ways w) (by positivity) ?_
    intro o ho I hs h₁ h₂
    have he : I = part w (2^(block o).1) (2^(block o).2) := by
      rw [part_index]
      exact Subset.antisymm (fun j hj => mem_filter.mpr ⟨hs hj,h₁ j hj⟩)
        (fun j hj => h₂ j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
    have h₀ := band_of_part (by exact one_le_pow₀ (by norm_num))
      (by exact one_le_pow₀ (by norm_num)) (he ▸ h₂ o ho rfl : o ∈ part w (2^(block o).1) (2^(block o).2))
    rw [he]
    exact h₀.block_gain h₇ hb hγ
  have h₂ : w.x^2*(w.W₀/w.A^3) ≤ w.x^5*w.W₀/w.A := by
    rw [← mul_div_assoc]
    gcongr ?_ * _ / ?_
    · exact w.mono (by decide)
    · exact le_self_pow₀ w.aone (by decide)
  have he : 3*w.x^5*w.W₀/w.A ≤ w.x^6*w.W₀/w.A := by
    rw [show w.x^6 = w.x*w.x^5 by ring]
    gcongr
    linarith [w.large]
  refine le_trans ?_ he
  refine (add_le_add le_rfl (h₁.trans h₂)).trans_eq ?_
  ring

theorem controlled_raw [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (hb : Budget (w.Y^2) w.x)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    (raw w.M w.N w.Q w.a F ξ)^2 ≤ w.x^13*w.Y^4/w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  obtain ⟨γ,hγ,he⟩ := amplify_short h₇.control hξ
  apply le_of_mul_le_mul_left _ (show 0 < w.L^2 by positivity)
  calc
    _ ≤ ((w.pool.card:ℝ)*w.x)^2*(raw w.M w.N w.Q w.a F ξ)^2 := by gcongr;exact w.enough
    _ = w.x^2*((w.pool.card:ℝ)*raw w.M w.N w.Q w.a F ξ)^2 := by ring
    _ ≤ w.x^2*(w.x^3*w.N^2*(w.x^6*w.W₀/w.A)) := by
      exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
        (first_gain h₇ hb hγ) (by positivity))) (by positivity)
    _ = w.L^2*(w.x^11*(w.M*w.N)^2/w.A) := by unfold Stage.M Stage.W₀;ring
    _ ≤ w.L^2*(w.x^11*(w.x*w.Y^2)^2/w.A) := by gcongr _*(_*?_^2/_);exact w.mn
    _ = _ := by ring

end
end
end Collisions.Bilinear
