module

public import MixedCube.SmallPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Testing the displacement against one further neighbour -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}
variable {y : ℤ → ℝ}

namespace Bundle
variable (h : Bundle M N R T b Δ t y S q a)
include h

theorem test_shift {θ : ℝ} (hi : m ∈ S) (hl : (m:ℝ)-l ≤ 2*M) (hl' : 0 < (m:ℝ)-l)
    (he : Near (((m:ℝ)-l)*(y m+θ)-b) (4/N)) :
    Near (((m:ℝ)-l)*(grid t q*θ)-grid t q*shift t q b*l/m) (12*grid t q/N) := by
  obtain ⟨z,hz⟩ := he
  have hp := h.gp
  have hm := h.scale.mp
  have hi' := hm.trans (h.loc m hi).1
  have hn := h.scale.np
  refine ⟨(grid t q:ℤ)*z-(m-l)*tick t q (y m)+tick t q b,?_⟩
  push_cast
  let G : ℝ := grid t q
  let A : ℝ := tick t q (y m)
  let B : ℝ := tick t q b
  have hu : ((m:ℝ)-l)*(G*θ)-G*shift t q b*l/m -
      (G*z-(m-l)*A+B) =
      G*(((m:ℝ)-l)*(y m+θ)-b-z) -
        G*(((m:ℝ)-l)*(y m-A/G-shift t q b/m)) := by
    unfold G A B shift
    field_simp
    ring
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) hu)) ((abs_sub ..).trans ?_)
  rw [abs_mul,abs_mul G,abs_mul ((m:ℝ)-l),abs_of_pos hl',abs_of_pos (show 0 < G from hp)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz hp.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul hl (h.real_lift hi)
    (abs_nonneg _) (by positivity)) hp.le)).trans_eq ?_
  field_simp
  ring

theorem reach_ok :
    100000*R ≤ reach M R T (grid t q*|shift t q b|) ∧
    reach M R T (grid t q*|shift t q b|) ≤ M ∧
    grid t q*|shift t q b| * reach M R T (grid t q*|shift t q b|)/M ≤ 1/(T^5*R^3) :=
  reach_spec h.scale (by positivity) (h.shift_small.trans (by norm_num))

theorem perturbation (hi : m ∈ S) (hl : 0 < l)
    (hu : (l:ℝ) ≤ reach M R T (grid t q*|shift t q b|)) :
    |grid t q*shift t q b*l/m| ≤ 1/(T^5*R^3) := by
  have hm := h.scale.mp
  have hp := hm.trans (h.loc m hi).1
  have hg := h.gp
  rw [abs_div,abs_mul,abs_mul,abs_of_pos hg,abs_of_pos hp,abs_of_pos (by exact_mod_cast hl : (0:ℝ)<l)]
  refine le_trans ?_ h.reach_ok.2.2
  rw [div_le_div_iff₀ hp hm]
  have hb : (0:ℝ) < l := by exact_mod_cast hl
  have he := mul_le_mul hu (h.loc m hi).1.le hm.le (hb.trans_le hu).le
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ grid t q*|shift t q b| by positivity)]

theorem precision :
    4096*M*(12*grid t q/N+1/(T^5*R^3)) ≤ width M R T := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hn := h.scale.np
  have he : 12*grid t q/N ≤ 1/(T^5*R^3) := by
    rw [div_le_div_iff₀ hn (by positivity)]
    have hh := mul_le_mul_of_nonneg_right h.grid_bound (by positivity : 0 ≤ T^5*R^3)
    linarith [h.scale.nB (by norm_num : (12:ℝ) ≤ 10^24)
      (by decide : 11 < 2048) (by decide : 8 ≤ 10)]
  refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity : 0 ≤ 4096*M)).trans ?_
  unfold width
  field_simp
  linarith [h.scale.big,le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)]

end Bundle

end
end
end Collisions.Graph
