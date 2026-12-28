module

public import MixedCube.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniqueness of the approximation across third neighbours -/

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

theorem slope : M*|α-Δ| ≤ 384*D/N := by
  have hm := h.scale.mp
  have hn := h.scale.np
  have hd := h.dp
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast (div_pos hm hd).trans_le h.mass)
  have he : 12*D ≤ M := by
    have hu := mul_le_mul_of_nonneg_right h.scale.one (sq_nonneg D)
    linarith [h.large,le_self_pow₀ h.one (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨j,hj,hg⟩ := distant_hit (q := 1) (a := i) (by norm_num) hd he h.mass
    (fun _ _ => one_dvd _)
  rw [Int.cast_one,mul_one] at hg
  have hb := (abs_sub ..).trans (add_le_add (h.line_error j hj) (h.line_error i hi))
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul] at hb
  have hc := (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans hb
  field_simp at hc ⊢
  linarith

theorem error : M^2*|q*α-a| ≤ T^26*R^10/N := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hn := h.scale.np
  refine h.leading.trans ?_
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.width ht.le)
    (by norm_num : (0:ℝ) ≤ 120000)).trans ?_
  field_simp
  linarith [h.scale.big]

theorem spaced {d : ℕ} (hsize : (d:ℝ) ≤ T^4*R^6) :
    (d:ℝ)*|q*Δ-a| ≤ 1/4 := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hn := h.scale.np
  have hp := h.qp
  have h1 : (d:ℝ)*|q*α-a| ≤ 1/8 := by
    have he : |q*α-a| ≤ T^26*R^10/N/M^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact h.error
    refine (mul_le_mul hsize he (abs_nonneg _) (by positivity)).trans ?_
    have hb := h.scale.xB (by norm_num : (8:ℝ) ≤ 10^24)
      (by decide : 30 < 4096) (by decide : 16 ≤ 20)
    field_simp
    linarith [mul_le_mul_of_nonneg_right h.scale.m1 (mul_pos hm hn).le]
  have h2 : (d:ℝ)*(q*|α-Δ|) ≤ 1/8 := by
    have he : |α-Δ| ≤ 384*(T*R^3)/N/M := by
      rw [le_div_iff₀ hm,mul_comm]
      exact h.slope.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.upper (by norm_num)) hn.le)
    refine (mul_le_mul hsize (mul_le_mul (h.denominators h.size).1 he (abs_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans ?_
    have hb := h.scale.xB (by norm_num : (3072:ℝ) ≤ 10^24)
      (by decide : 9 < 4096) (by decide : 15 ≤ 20)
    field_simp
    linarith
  have hb : |q*Δ-a| ≤ |q*α-a| + q*|α-Δ| := by
    rw [show (q:ℝ)*Δ-a = (q*α-a)-q*(α-Δ) by ring]
    exact (abs_sub ..).trans_eq (by rw [abs_mul,abs_of_pos hp])
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)]

end Approx

end
end
end Collisions.Graph
