module

public import MixedCube.Spacing
public import KloostermanComplements.PrimitiveCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Bounding a quadratic fibre by the annihilator of its slope -/

namespace Collisions.Local
open Finset Complements LocalCube Sampling.Cubes Spectrum Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {q d i : ℕ} [NeZero q] {x y z h k b c : ZMod q}
  {F : ZMod q → ℂ} {ν : ℝ} {S : Finset (ZMod q)}


def cost (x : ZMod q) : ℝ := (annihilator x).card

theorem cost_nn (x : ZMod q) : 0 ≤ cost x := Nat.cast_nonneg _

theorem translate_bound (x : ZMod q)
    (hu : ∀ a ∈ S, ∀ b ∈ S, x*(a-b) = 0) : (S.card:ℝ) ≤ cost x := by
  by_cases hh : S.Nonempty
  · obtain ⟨z,hz⟩ := hh
    exact Nat.cast_le.mpr (card_le_card_of_injOn (fun a => a-z)
      (fun a ha => mem_filter.mpr ⟨mem_univ _,hu a ha z hz⟩)
      (fun _ _ _ _ he => sub_left_inj.mp he))
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
    exact cost_nn _

theorem cross_zero (hd : d ∈ q.divisors) (hx : d ∣ x.val) (hy : q/d ∣ y.val) :
    x*y = 0 := by
  have hh : q ∣ x.val*y.val :=
    by simpa only [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] using mul_dvd_mul hx hy
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hh

def branch (b : ZMod q) (d : ℕ) :=
  univ.filter fun x : ZMod q => d ∣ x.val ∧ q/d ∣ (x+b).val

theorem branch_cost (b : ZMod q) (hd : d ∈ q.divisors) :
    ((branch b d).card:ℝ) ≤ cost b := by
  apply translate_bound
  intro u hu v hv
  obtain ⟨hr,hs⟩ := (mem_filter.mp hu).2
  obtain ⟨ht,_⟩ := (mem_filter.mp hv).2
  obtain ⟨_,hw⟩ := (mem_filter.mp hv).2
  linear_combination cross_zero hd hr hw - cross_zero hd ht hs

theorem shifted_cost (b : ZMod q) :
    ((univ.filter fun x => x*(x+b) = 0).card:ℝ) ≤ q.divisors.card * cost b := by
  refine of_cover (branch b) ?_ (fun _ hd => branch_cost b hd)
  intro x hx
  obtain ⟨d,hd,hu,hv⟩ := zero_cover (mem_filter.mp hx).2
  exact ⟨d,hd,mem_filter.mpr ⟨mem_univ _,hu,hv⟩⟩

theorem fibre_cost (h d : ZMod q) :
    countAt (parabola d) (parabola d h) ≤ q.divisors.card * cost (h+(h+d)) := by
  rw [countAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun z => z-h) ?_
    (fun _ _ _ _ he => sub_left_inj.mp he))) (shifted_cost _)
  intro z hz
  have hh := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change (z-h)*(z-h+(h+(h+d))) = 0
  rw [show (z-h)*(z-h+(h+(h+d))) = parabola d z-parabola d h by unfold parabola;ring,
    hh,sub_self]

end
end
end Collisions.Local
