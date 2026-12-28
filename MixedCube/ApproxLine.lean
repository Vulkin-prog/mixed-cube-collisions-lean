module

public import MixedCube.ApproxSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The approximating fraction on each opening pair -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}
variable {q : ℕ} {a : ℤ}

namespace Approx
variable (h : Approx M N R T D w α ν b Δ t y S q a)
include h

theorem affine_error (hi : m ∈ S) :
    (q:ℝ)*M*|(α*m+ν)-((m:ℝ)-t)*(a/q)| ≤
      240000*T*D^2*w+T^3*D^2*w := by
  have hp := h.qp
  have hm := h.scale.mp
  rw [show α*m+ν-((m:ℝ)-t)*(a/q) = (α-a/q)*m+(ν+t*(a/(q:ℝ))) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (hm.trans (h.loc m hi).1)]
  refine add_le_add ?_ h.constant_term
  have he := mul_le_mul_of_nonneg_left (h.loc m hi).2
    (by positivity : 0 ≤ (q:ℝ)*M*|α-a/q|)
  linarith [h.leading']

theorem small_error (hi : m ∈ S) :
    Near (t*y m-((m:ℝ)-t)*(a/q)) (1/(1000*q*M)) := by
  have hp := h.qp
  have hm := h.scale.mp
  have hn := h.scale.np
  have ht := h.scale.tp
  have hd := h.dp
  have hw := h.wp
  refine ((h.fit m hi).add (Near.abs (le_refl |(α*m+ν)-((m:ℝ)-t)*(a/q)|))).change
    (by ring) ?_
  have h1 : T^3*D^2*w ≤ 1/1000000 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h.width (by positivity)).trans ?_
    have he := h.scale.nB (by norm_num : (1000000:ℝ) ≤ 10^24)
      (by decide : 27 < 2048) (by decide : 10 ≤ 10)
    field_simp
    linarith
  have he := mul_le_mul_of_nonneg_right h.size hw.le
  have he' : (q:ℝ)*w ≤ 1/1000000 := by
    have hh := mul_le_mul_of_nonneg_right
      (show 10^11*T ≤ T^3 by field_simp;linarith [h.scale.big,le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)]) (by positivity : 0 ≤ D^2*w)
    linarith
  have hu := mul_le_mul_of_nonneg_right
    (show 240000*T ≤ T^3 by field_simp;linarith [h.scale.big,le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)]) (by positivity : 0 ≤ D^2*w)
  rw [le_div_iff₀ (by positivity),add_mul,show w/(4*M)*(1000*q*M) = 250*q*w by field_simp;ring]
  linarith [h.affine_error hi]

end Approx

/-- The fraction on the line. The final spacing inequality is independent
of the chosen third neighbour. -/
structure Line (R T Δ : ℝ) (q : ℕ) (a : ℤ) : Prop where
  pos : 0 < q
  cop : IsCoprime (q:ℤ) a
  size : (q:ℝ) ≤ T^4*R^6
  spaced : ∀ d : ℕ, (d:ℝ) ≤ T^4*R^6 → (d:ℝ)*|q*Δ-a| ≤ 1/4

theorem Fit.line_at (h : Fit M N R T D w α ν b Δ t y S) (hi : m ∈ S) :
    ∃ (q : ℕ) (a : ℤ), Line R T Δ q a ∧
      Near (t*y m-((m:ℝ)-t)*(a/q)) (1/(1000*q*M)) := by
  obtain ⟨q,a,hq,ha,hb,hc⟩ := h.test.reduced
  have hh : Approx M N R T D w α ν b Δ t y S q a := ⟨h,hq,ha,hb,hc⟩
  exact ⟨q,a,⟨hq,ha,(h.denominators hb).1,fun _ => hh.spaced⟩,hh.small_error hi⟩

end
end
end Collisions.Graph
