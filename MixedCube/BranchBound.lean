module

public import MixedCube.RootClasses
public import MixedCube.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Spacing within a divisor branch and across discriminants -/

namespace Collisions.Fibre
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {q d : ℕ} {a t : ℤ} {s : Finset ℤ} {W : ℝ}

theorem int_gap {x y : ℤ} (hne : x ≠ y) (hd : (d:ℤ) ∣ x-y) :
    (d:ℝ) ≤ |(x:ℝ) - y| := by
  rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natCast_dvd.mp hd)

theorem branch_count (hq : 0 < q) (hd : d ∈ q.divisors) {z : ℤ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x:ℝ)-y ≤ q)
    (hb : ∀ x ∈ s, branch q d t z x) :
    (s.card:ℝ) ≤ 2*(d.gcd (q/d):ℝ) := by
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hl := (Nat.gcd_mul_lcm d (q/d)).trans he
  have hp := Nat.pos_of_dvd_of_pos (show d.lcm (q/d) ∣ q from ⟨_,(mul_comm ..).trans hl |>.symm⟩) hq
  have hg := Nat.pos_of_dvd_of_pos (show d.gcd (q/d) ∣ q from ⟨_,hl.symm⟩) hq
  have ht : (0:ℝ) < d.lcm (q/d) := by exact_mod_cast hp
  refine (packing (fun x : ℤ => (x:ℝ)) ht (by positivity) hs (fun x hx y hy hn =>
    int_gap hn (branch_gap (hb x hx) (hb y hy)))).trans ?_
  have hq' : (q:ℝ) = (d.gcd (q/d):ℝ) * (d.lcm (q/d):ℝ) := by exact_mod_cast hl.symm
  rw [hq',mul_div_cancel_right₀ _ ht.ne']
  linarith [show (1:ℝ) ≤ d.gcd (q/d) by exact_mod_cast hg]

theorem discriminants {g : ℕ} (hg : 0 < g) (hw : 0 ≤ W)
    (hs : ∀ c ∈ s, ∀ y ∈ s, (c:ℝ)-y ≤ W)
    (hb : ∀ c ∈ s, (g:ℤ)^2 ∣ a*t^2+4*c) :
    (s.card:ℝ) ≤ 1 + 4*W/(g:ℝ)^2 := by
  refine packing (fun x : ℤ => ((4*x:ℤ):ℝ)) (by positivity) (by positivity) ?_ ?_
  · intro x hx y hy
    push_cast
    linarith [hs x hx y hy]
  · intro x hx y hy hn
    have he := dvd_sub (hb x hx) (hb y hy)
    rw [add_sub_add_left_eq_sub,← Int.natCast_pow] at he
    simpa only [Nat.cast_pow] using int_gap (show 4*x ≠ 4*y by omega) he

theorem product_bound {g : ℕ} (hg : 0 < g) (hs : g^2 ∣ q) (hq : 0 < q) (hw : 0 ≤ W) :
    (1+4*W/(g:ℝ)^2)*(2*g) ≤ 2*Real.sqrt q+8*W := by
  have hp : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hi := Real.le_sqrt_of_sq_le (x := (g:ℝ)) (y := q) (by exact_mod_cast Nat.le_of_dvd hq hs)
  rw [add_mul,one_mul,div_mul_eq_mul_div,show 4*W*(2*g)/(g:ℝ)^2 = 8*W/g by field_simp;ring]
  exact add_le_add (by linarith) (div_le_self (by positivity) hp)

end
end
end Collisions.Fibre
