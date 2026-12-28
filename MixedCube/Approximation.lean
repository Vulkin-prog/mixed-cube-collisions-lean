module

public import MixedCube.LeadingFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From the leading coefficient to a simultaneous approximation -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}

/-- The approximation selected on one pair or one triple. -/
structure Approx (M N R T D w α ν b Δ : ℝ) (t : ℤ) (y : ℤ → ℝ) (S : Finset ℤ)
    (q : ℕ) (a : ℤ) : Prop extends Fit M N R T D w α ν b Δ t y S where
  positive : 0 < q
  cop : IsCoprime (q:ℤ) a
  size : (q:ℝ) ≤ 10^11*T*D^2
  leading : M^2*|q*α-a| ≤ 120000*T*D^2*w

variable {q : ℕ} {a : ℤ}

namespace Approx
variable (h : Approx M N R T D w α ν b Δ t y S q a)
include h

theorem qp : 0 < (q:ℝ) := by exact_mod_cast h.positive

theorem leading' : (q:ℝ)*M^2*|α-a/q| ≤ 120000*T*D^2*w := by
  have hp := h.qp
  rw [mul_comm (q:ℝ),mul_assoc,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,
    mul_div_cancel₀ _ hp.ne']
  exact h.leading

theorem residual :
    ∃ f, Residual M N w (α-a/q) (ν+t*(a/(q:ℝ))) (t*b) q a t S f := by
  choose! z hz using (fun i hi => h.toFit.hit (m := i) hi)
  have hp := h.qp
  have ht := h.scale.tp
  have hd := h.dp
  have hw := h.wp
  have hu := h.precise
  have hv : 0 < T*D^2*w := by positivity
  refine ⟨fun i => a*i*(i-t)-q*z i,h.scale.mp,h.scale.order,h.positive,h.cop,h.gap,
    fun i hi => ?_,⟨α-Δ,fun i hi => ?_⟩,hw.le,?_,?_,fun i _ => ?_,fun i hi => ?_⟩
  · rw [abs_of_pos (h.scale.mp.trans (h.loc i hi).1)]
    exact (h.loc i hi).2
  · convert h.line_error i hi using 2
    ring
  · linarith [mul_le_mul_of_nonneg_right h.size hw.le]
  · linarith [h.leading']
  · exact ⟨z i,by ring⟩
  · push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hz i hi) hp.le)
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    congr 1
    field_simp
    ring

theorem constant_term :
    (q:ℝ)*M*|ν+t*(a/(q:ℝ))| ≤ T^3*D^2*w := by
  obtain ⟨f,hf⟩ := h.residual
  have ht := h.scale.tp
  have hw := h.wp
  refine hf.intercept h.one h.scale.big h.mass (h.denominators h.size).2 h.size
    (h.scale.denom h.one h.upper) h.room ?_ h.leading'
  have hu := mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by decide : (2:ℕ) ≠ 0))
    (mul_pos ht hw).le
  linarith [h.precise,show 0 ≤ T*D^2*w by positivity]

end Approx

end
end
end Collisions.Graph
