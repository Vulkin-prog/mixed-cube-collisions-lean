module

public import MixedCube.RealLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Eliminating the common right label with two consecutive row differences -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}

def err (t : ℤ) (Δ : ℝ) (y : ℤ → ℝ) (i : ℤ) :=
  center (t*y i-((i:ℝ)-t)*Δ)

def cross (t l : ℤ) (Δ δ : ℝ) (y : ℤ → ℝ) (i : ℤ) :=
  l*err t Δ y i-t*err l δ y i

theorem err_congr (t : ℤ) (Δ : ℝ) (y : ℤ → ℝ) (i : ℤ) :
    Near (t*y i-((i:ℝ)-t)*Δ-err t Δ y i) 0 :=
  center_shift _

theorem cross_congr (t l : ℤ) (Δ δ : ℝ) (y : ℤ → ℝ) (i : ℤ) :
    Near (((t:ℝ)*δ-l*Δ)*i+t*(l:ℝ)*(Δ-δ)-cross t l Δ δ y i) 0 := by
  refine (((err_congr t Δ y i).mul l).sub ((err_congr l δ y i).mul t)).change ?_ ?_
  · unfold cross
    ring
  · simp

structure Third (M N R T b Δ δ : ℝ) (t l : ℤ) (y : ℤ → ℝ) (S : Finset ℤ)
    : Prop extends Pair M N b Δ t y S where
  scale : Scale M N R T
  pos : 0 < t
  small : (t:ℝ) ≤ 100000*R
  long : 0 < l
  upper : (l:ℝ) ≤ width M R T
  distant : (t:ℝ)*width M R T ≤ T^2*R*l
  count : thirdQuota M R T ≤ S.card
  other : ∀ i ∈ S, Near (l*y i-((i:ℝ)-l)*δ) (8/N)

namespace Third
variable (h : Third M N R T b Δ δ t l y S)
include h

theorem lp : 0 < (l:ℝ) := by exact_mod_cast h.long
theorem tp : 0 < (t:ℝ) := by exact_mod_cast h.pos
theorem tle : (t:ℝ) ≤ l := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hu : T^2*R ≤ width M R T := by
    rw [width,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (h.scale.mB (by norm_num : (1:ℝ) ≤ 10^24)
      (by decide : 5 < 2048) (by decide : 4 ≤ 4))
  exact le_of_mul_le_mul_right (h.distant.trans ((mul_le_mul_of_nonneg_right hu h.lp.le).trans_eq
    (mul_comm ..))) h.scale.wp

theorem bound (hm : m ∈ S) : |cross t l Δ δ y m| ≤ (l:ℝ)*(16/N) := by
  have he : |err t Δ y m| ≤ 8/N := center_le (h.line _ hm)
  have hf : |err l δ y m| ≤ 8/N := center_le (h.other _ hm)
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h.tp,abs_of_pos h.lp]
  exact (add_le_add (mul_le_mul_of_nonneg_left he h.lp.le) (mul_le_mul h.tle hf
    (abs_nonneg _) h.lp.le)).trans_eq (by ring)

theorem width_bound (hm : m ∈ S) :
    |cross t l Δ δ y m| ≤ 16*width M R T/N :=
  (h.bound hm).trans ((mul_le_mul_of_nonneg_right h.upper (by have := h.scale.np;positivity)).trans_eq
    (by ring))

theorem centering (hm : m ∈ S) :
    center (((t:ℝ)*δ-l*Δ)*m+t*(l:ℝ)*(Δ-δ)) = cross t l Δ δ y m := by
  refine center_eq (cross_congr ..) ((h.width_bound hm).trans_lt ?_)
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hn := h.scale.np
  have ha : 32 < T^3*R^3 := by
    linarith [le_mul_of_one_le_right (pow_pos ht 3).le (one_le_pow₀ (n := 3) h.scale.density),
      h.scale.big,le_self_pow₀ h.scale.one (by decide : (3:ℕ) ≠ 0)]
  unfold width
  field_simp
  linarith [mul_lt_mul_of_pos_right ha hn,h.scale.order]

end Third

end
end
end Collisions.Graph
