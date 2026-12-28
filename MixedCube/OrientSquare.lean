module

public import MixedCube.ZeroFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Choosing the sign of one step by comparing two annihilators -/

namespace Collisions.Local
open Finset Complements LocalCube Sampling.Cubes Spectrum Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {q d i : ℕ} [NeZero q] {x y z h k b c : ZMod q}
  {F : ZMod q → ℂ} {ν : ℝ} {S : Finset (ZMod q)}


theorem reflect_square (F : ZMod q → ℂ) (h k : ZMod q) :
    squareMean F (-h) k = star (squareMean F h k) := by
  rw [squareMean,squareMean,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    star_div₀,star_natCast,star_sum]
  refine congrArg (· / (Fintype.card (ZMod q):ℂ))
    (Fintype.sum_equiv (Equiv.addRight (-h)) _ _ ?_)
  intro x
  simp only [Equiv.coe_addRight,multiplicativeDerivative,star_mul,star_star]
  rw [show x+-h+k+h=x+k by ring,show x+-h+h=x by ring,
    show x+k+-h=x+-h+k by ring]
  ring

def good (F : ZMod q → ℂ) (h k : ZMod q) :=
  if cost (h+k) ≤ cost (k-h) then ‖squareMean F h k‖^2 else 0

theorem orient (F : ZMod q → ℂ) (h k : ZMod q) :
    ‖squareMean F h k‖^2 ≤ good F h k + good F (-h) k := by
  unfold good
  rw [reflect_square,norm_star,neg_add_eq_sub,sub_neg_eq_add,add_comm k h]
  split_ifs <;> linarith [sq_nonneg ‖squareMean F h k‖]

theorem oriented (F : ZMod q → ℂ) :
    gowersNorm 3 F^8 ≤ 2*𝔼 d, 𝔼 h, good F h (h+d) := by
  rw [cube_order_three]
  refine le_trans (expect_le_expect (fun h _ => expect_le_expect (fun k _ =>
    orient F h k))) ?_
  simp only [expect_add_distrib]
  have hr : (𝔼 h, 𝔼 k, good F (-h) k) = 𝔼 h, 𝔼 k, good F h k :=
    Fintype.expect_equiv (Equiv.neg _) _ _ fun _ => rfl
  rw [hr,← two_mul,expect_comm (f := fun d h => good F h (h+d))]
  exact le_of_eq (congrArg (2*·) (expect_congr rfl fun h _ =>
    (Fintype.expect_equiv (Equiv.addLeft h) _ _ (fun d => rfl)).symm))

end
end
end Collisions.Local
