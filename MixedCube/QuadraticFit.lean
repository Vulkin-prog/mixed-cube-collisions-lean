module

public import MixedCube.AffineError
public import MixedCube.InterceptBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two and three neighbour arguments at a common scale -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}

/-- Common input for the two branches. The denominator depends on D and
the quality of the fit depends on the product D²w. -/
structure Fit (M N R T D w α ν b Δ : ℝ) (t : ℤ) (y : ℤ → ℝ) (S : Finset ℤ) : Prop
    extends Pair M N b Δ t y S where
  scale : Scale M N R T
  pos : 0 < t
  small : (t:ℝ) ≤ 100000*R
  one : 1 ≤ D
  upper : D ≤ T*R^3
  room : 10^16*T^2*D^2 ≤ M
  mass : M/D ≤ S.card
  width : D^2*w ≤ T^24*R^10/N
  low : 8*(t:ℝ)/N ≤ w
  line_error : ∀ i ∈ S, |(α-Δ)*i+(ν+t*Δ)| ≤ 16/N
  fit : ∀ i ∈ S, Near (t*y i-(α*i+ν)) (w/(4*M))

namespace Scale
variable (h : Scale M N R T)
include h

theorem denom (hd : 1 ≤ D) (hu : D ≤ T*R^3) :
    10^20*T^2*D^3 ≤ N := by
  have ht := h.tp
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ D) hu 3)
    (by positivity : 0 ≤ 10^20*T^2)).trans ?_
  refine le_trans (le_of_eq ?_) (h.nB (by norm_num : (10^20:ℝ) ≤ 10^24)
    (by decide : 5 < 2048) (by decide : 9 ≤ 10))
  ring

theorem small_fit (a : Pair M N b Δ t y S) (ht : 0 < t) (ht' : (t:ℝ) ≤ 100000*R)
    (hs : quota M R T ≤ S.card) (hm : M ≤ T^20*R^6) :
    Fit M N R T (T*R^2) (T*M/N) Δ (-t*Δ) b Δ t y S := by
  have hr := h.rp
  have hp := h.tp
  have hx := h.mp
  have hn := h.np
  refine ⟨a,h,ht,ht',one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.density),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.density (by decide)) hp.le,?_,hs,?_,?_,?_,?_⟩
  · exact le_trans (le_of_eq (by ring)) (h.mB (by norm_num : (10^16:ℝ) ≤ 10^24)
      (by decide : 4 < 2048) (by decide : 4 ≤ 4))
  · field_simp
    exact hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h.one (by decide)) (by positivity))
  · rw [div_le_div_iff_of_pos_right hn]
    linarith [mul_le_mul_of_nonneg_right h.big hx.le,h.long]
  · intro i _
    simp only [sub_self,zero_mul,neg_mul,neg_add_cancel,add_zero,abs_zero]
    positivity
  · intro i hi
    refine (a.line i hi).change (by ring) ?_
    field_simp
    linarith [h.big]

theorem large_fit (a : Third M N R T b Δ δ t l y S) (hm : T^20*R^6 ≤ M) :
    ∃ α ν : ℝ, Fit M N R T (T*R^3) (shrink N R T) α ν b Δ t y S := by
  have hr := h.rp
  have hp := h.tp
  have hx := h.mp
  have hn := h.np
  obtain ⟨α,ν,he⟩ := a.approximation
  refine ⟨α,ν,a.toPair,h,a.pos,a.small,
    one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.density),
    le_rfl,?_,a.count,?_,?_,fun i hi => (he i hi).1,fun i hi => (he i hi).2⟩
  · refine le_trans (le_of_eq (by ring)) ((h.mono (by norm_num : (10^16:ℝ) ≤ 10^24)
      (by decide : 4 < 20) (by decide : 6 ≤ 6)).trans hm)
  · unfold shrink
    field_simp
    exact one_le_pow₀ h.one
  · rw [shrink,div_le_div_iff_of_pos_right hn]
    linarith [a.small,h.mono (by norm_num : (800000:ℝ) ≤ 10^24)
      (by decide : 0 < 6) (by decide : 1 ≤ 4)]

end Scale

end
end
end Collisions.Graph
