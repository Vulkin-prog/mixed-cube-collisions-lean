module

public import MixedCube.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The common value of the edge product and its real displacement -/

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

theorem product_lift (hi : m ∈ S) :
    ∃ z : ℤ, tick t q b = m*tick t q (y m)-grid t q*z ∧
      |m*y m-b-z| ≤ 4/N ∧ |(grid t q:ℝ)*b-tick t q b| ≤ 3/1000 := by
  obtain ⟨z,hz⟩ := h.main m hi
  have ht := (h.tick_info hi).1
  have hm := h.scale.mp
  have hn := h.scale.np
  have hp := hm.trans (h.loc m hi).1
  have he : |(grid t q:ℝ)*b-((m*tick t q (y m)-grid t q*z:ℤ):ℝ)| ≤ 3/1000 := by
    push_cast
    rw [show (grid t q:ℝ)*b-(m*(tick t q (y m):ℝ)-grid t q*z) =
      m*(grid t q*y m-tick t q (y m))-grid t q*(m*y m-b-z) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos h.gp]
    have hu := mul_le_mul (h.loc m hi).2 ht (abs_nonneg _) (by positivity)
    have hv := mul_le_mul_of_nonneg_left hz h.gp.le
    rw [show 2*M*(1/(1000*M)) = 2/1000 by field_simp] at hu
    rw [show (grid t q:ℝ)*(4/N) = 4*grid t q/N by ring] at hv
    linarith [h.cost]
  have hc := tick_of_close (he.trans_lt (by norm_num : (3:ℝ)/1000 < 1/2))
  exact ⟨z,hc,hz,by rwa [hc]⟩

theorem product_congr (hi : m ∈ S) :
    (grid t q:ℤ) ∣ m*tick t q (y m)-tick t q b := by
  obtain ⟨z,hz,_⟩ := h.product_lift hi
  exact ⟨z,by rw [hz];ring⟩

theorem quadratic_congr (hi : m ∈ S) :
    (q:ℤ) ∣ a*m*(m-t)-tick t q b := by
  have hg : q ∣ grid t q := dvd_mul_left _ _
  have hx := dvd_trans (Int.natCast_dvd_natCast.mpr hg) (h.product_congr hi)
  have he := dvd_sub hx (dvd_mul_of_dvd_right (h.tick_info hi).2 m)
  convert he using 1
  ring

theorem shift_small : (grid t q:ℝ)*|shift t q b| ≤ 3/1000 := by
  obtain ⟨m,hm⟩ := card_pos.mp (by exact_mod_cast h.scale.qp.trans_le h.mass)
  obtain ⟨_,_,_,ht⟩ := h.product_lift hm
  rw [shift,← abs_of_pos h.gp,← abs_mul,abs_of_pos h.gp,mul_sub,mul_div_cancel₀ _ h.gp.ne']
  exact ht

theorem real_lift (hi : m ∈ S) :
    |y m-(tick t q (y m):ℝ)/grid t q-shift t q b/m| ≤ 4/(M*N) := by
  obtain ⟨z,hz,he,_⟩ := h.product_lift hi
  have hp := h.scale.mp
  have hn := h.scale.np
  have hm := hp.trans (h.loc m hi).1
  have hg := h.gp
  rw [shift,hz]
  push_cast
  rw [show y m-(tick t q (y m):ℝ)/grid t q-
    (b-(m*(tick t q (y m):ℝ)-grid t q*z)/grid t q)/m =
      (m*y m-b-z)/m by field_simp;ring,abs_div,abs_of_pos hm]
  refine (div_le_div_of_nonneg_right he hm.le).trans ?_
  field_simp
  linarith [(h.loc m hi).1]

end Bundle

end
end
end Collisions.Graph
