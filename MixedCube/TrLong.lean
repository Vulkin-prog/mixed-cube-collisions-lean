module

public import MixedCube.TrPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The prime weight on a single long interval -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open FreeNumerator (upto mem_upto upto_pos)
variable {η ε γ δ σ X Q U B s t y : ℝ} {a : ℤ} {q c : ℕ}

/-- Keep the main term y/φ(q) when passing from ψ to θ. -/
theorem raw_saving (hl : 0 < η) (hu : η < 1/19200) : Saving η rawTheta := by
  obtain ⟨γ,σ,hg,hs,h⟩ := psi_saving hl hu
  let δ := min (σ/2) (1/30)
  have he : 0 < δ := by unfold δ;positivity
  have hd : δ ≤ σ/2 := min_le_left ..
  have hd' : δ ≤ 1/30 := min_le_right ..
  refine ⟨γ,δ,hg,he,?_⟩
  filter_upwards [h,power_loss hl hu,eventually_ge_atTop (1:ℝ),
    eventually_rpow_dominates 2 (show 1-2*δ < 1-δ by linarith)] with X hh ht hx hb
  refine (hh.drop ht).mono le_rfl (le_trans ?_ hb)
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

theorem theta_prefix (ht : s ≤ t) (q c : ℕ) :
    |theta (slice (cells s t) q c) - (t-s)/q.totient| =
      ‖rawTheta t q c - rawTheta s q c‖ := by
  simp only [rawTheta,theta,slice,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sum_filter]
  rw [cells_diff ht,sub_div,sub_sub_sub_comm]

theorem theta_count (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ X) (q c : ℕ) :
    theta (slice (cells s t) q c) ≤ primeCount (slice (cells s t) q c)*Real.log X := by
  unfold theta primeCount
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h,hp⟩ := mem_filter.mp hn
  exact Real.log_le_log (by exact_mod_cast hp.pos)
    (((mem_cells hs ht).mp (mem_filter.mp h).1).2.trans hu)

/-- A single local prefix budget controls all long intervals and all the classes. -/
theorem long_interval (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ X)
    (he : ∀ y : ℝ, 0 ≤ y → y ≤ X → ‖rawTheta y q c‖ ≤ B)
    (hl : 4*B ≤ (t-s)/q.totient) :
    (t-s)/(2*q.totient) ≤ primeCount (slice (cells s t) q c)*Real.log X := by
  have hi := (norm_sub_le (rawTheta t q c) (rawTheta s q c)).trans
    (add_le_add (he t (hs.trans ht) hu) (he s hs (ht.trans hu)))
  rw [← theta_prefix ht] at hi
  refine le_trans ?_ (theta_count hs ht hu q c)
  rw [mul_comm (2:ℝ),← div_div]
  linarith [(abs_le.mp hi).1]

end
end
end Collisions.Transfer
