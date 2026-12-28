module

public import MixedCube.QuadraticFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Applying the density-squared recurrence to the perturbed row -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}

namespace Fit
variable (h : Fit M N R T D w α ν b Δ t y S)
include h

theorem dp : 0 < D := zero_lt_one.trans_le h.one
theorem tp : 0 < (t:ℝ) := by exact_mod_cast h.pos
theorem wp : 0 < w := (div_pos (mul_pos (by norm_num) h.tp) h.scale.np).trans_le h.low
theorem gap : |(t:ℝ)| ≤ M := by rw [abs_of_pos h.tp];exact h.small.trans h.scale.long

theorem large : 10^16*T*D^2 ≤ M :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)) (by norm_num)) (sq_nonneg _)).trans h.room

theorem precise : 10^12*T*D^2*w ≤ 1 := by
  have ht := h.scale.tp
  have hn := h.scale.np
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.width ht.le)
    (by norm_num : (0:ℝ) ≤ 10^12)).trans ?_
  have hu := h.scale.nB (by norm_num : (10^12:ℝ) ≤ 10^24)
    (by decide : 25 < 2048) (by decide : 10 ≤ 10)
  field_simp
  linarith

theorem hit (hi : m ∈ S) :
    Near (α*(m:ℝ)^2+ν*m+ -((t:ℝ)*b)) w := by
  have hm := h.scale.mp
  have hl := h.loc m hi
  have hu : |(m:ℝ)| ≤ 2*M := by rw [abs_of_pos (hm.trans hl.1)];exact hl.2
  refine (((h.main m hi).mul t).sub ((h.fit m hi).mul_le _ hu)).change (by ring) ?_
  rw [abs_of_pos h.tp,show 2*M*(w/(4*M)) = w/2 by field_simp;ring,
    show (t:ℝ)*(4/N) = (8*t/N)/2 by ring]
  linarith [h.low]

theorem test : Recurrence.Test (M*N) T M D w α ν (-(t*b)) S := by
  refine ⟨h.scale.budget,h.scale.mx,h.one,h.large,h.wp.le,?_,?_,h.mass,fun _ hi => h.hit hi⟩
  · have hh := mul_le_mul_of_nonneg_right h.scale.one
      (mul_nonneg (sq_nonneg D) h.wp.le)
    linarith [h.precise,mul_nonneg (sq_nonneg D) h.wp.le]
  · intro i hi
    have hh := h.loc i hi
    rw [abs_of_pos (h.scale.mp.trans hh.1)]
    linarith [h.scale.mp]

theorem denominators {q : ℕ} (hq : (q:ℝ) ≤ 10^11*T*D^2) :
    (q:ℝ) ≤ T^4*R^6 ∧ (q.divisors.card:ℝ) ≤ T := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hd := h.dp
  have hh : (q:ℝ) ≤ T^4*R^6 := by
    refine hq.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.le h.upper 2) (by positivity)).trans ?_)
    field_simp
    linarith [h.scale.big]
  have hn : (q:ℝ) ≤ N := hh.trans (by
    simpa using h.scale.nB (by norm_num : (1:ℝ) ≤ 10^24)
      (by decide : 4 < 2048) (by decide : 6 ≤ 10))
  exact ⟨hh,h.scale.budget.tau _ (hn.trans ((le_mul_of_one_le_left h.scale.np.le
    h.scale.m1).trans (le_self_pow₀ h.scale.budget.scale (by decide))))⟩

end Fit

end
end
end Collisions.Graph
