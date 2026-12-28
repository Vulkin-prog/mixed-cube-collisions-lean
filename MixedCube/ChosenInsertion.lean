module

public import MixedCube.SurvivorSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One greedy selection controls the whole mixed moment -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


theorem average_face {Q : ZMod p → ℝ} (ht : 0 ≤ T) (hQ : (𝔼 h, Q h^2) ≤ T^2)
    (F : ZMod p → ℂ) :
    (𝔼 h, Q h*faceNorm F h) ≤ T*gowersNorm 3 F^4 := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : (𝔼 h, faceNorm F h^2) = (gowersNorm 3 F^4)^2 := by
    simp only [faceNorm,← pow_mul]
    exact (gowersNorm_derivative 1 F).symm
  rw [mul_pow,← he]
  exact (expect_mul_sq_le_sq_mul_sq univ Q (faceNorm F)).trans
    (mul_le_mul_of_nonneg_right hQ (by positivity))

theorem selected_face (hy : 0 < Y) (hh : selected G F H ξ ≤ p/Y^2) :
    (𝔼 h, topA G F H ξ h^2) ≤ (1/Y)^2 := by
  have hp := NeZero.pos p
  have h : ∑ h, topA G F H ξ h^2 = selected G F H ξ := by
    simp only [topA,sizeA,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,← sum_filter,filter_mem_eq_inter,univ_inter,selected]
  rw [Fintype.expect_eq_sum_div_card,h,ZMod.card]
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by field_simp)

theorem Choice.insertion (hc : Choice G F H ξ Y) (hy : 0 < Y)
    (hF : Fourth F 1) (ht : 0 ≤ T) (hG : Fourth G T)
    (hh : selected G F H ξ ≤ p/Y^2) :
    ‖insertAt 3 G F‖ ≤ (T+1)/Y*gowersNorm 3 F^4 := by
  rw [insert_succ]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun h _ => hc.face hy hF ht hG h)).trans ?_)
  rw [expect_add_distrib,add_div,add_mul]
  refine add_le_add (average_face (Q := fun _ => T/Y) (by positivity) ?_ F)
    (average_face (by positivity) (selected_face hy hh) F)
  exact (Fintype.expect_const _).le

end
end
end Collisions.Cube
