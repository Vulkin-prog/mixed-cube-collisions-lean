module

public import MixedCube.SquareStep
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-! # Factoring the difference of two quadratic values -/

namespace Collisions.Fibre
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {q d e : ℕ} {a t x y z c : ℤ} {s : Finset ℤ}

/-- The two congruences attached to a divisor. The factors need not be coprime. -/
def branch (q d : ℕ) (t z x : ℤ) : Prop :=
  (d:ℤ) ∣ x-z ∧ ((q/d:ℕ):ℤ) ∣ x+z-t

theorem branch_exists (hq : 0 < q) (ha : IsCoprime (q:ℤ) a)
    (hx : (q:ℤ) ∣ a*x*(x-t)-c) (hz : (q:ℤ) ∣ a*z*(z-t)-c) :
    ∃ d ∈ q.divisors, branch q d t z x := by
  have hh : (q:ℤ) ∣ (x-z)*(x+z-t) := by
    apply ha.dvd_of_dvd_mul_left
    rw [show a*((x-z)*(x+z-t)) = (a*x*(x-t)-c)-(a*z*(z-t)-c) by ring]
    exact dvd_sub hx hz
  rw [Int.natCast_dvd,Int.natAbs_mul,Nat.dvd_mul] at hh
  obtain ⟨d,e,hd,he,h⟩ := hh
  have hf : d ∣ q := ⟨e,h.symm⟩
  have hp := Nat.pos_of_dvd_of_pos hf hq
  have hv : q/d = e := by rw [← h,Nat.mul_div_cancel_left _ hp]
  exact ⟨d,Nat.mem_divisors.mpr ⟨hf,hq.ne'⟩,Int.natCast_dvd.mpr hd,
    Int.natCast_dvd.mpr (hv.symm ▸ he)⟩

theorem branch_gap (hx : branch q d t z x) (hy : branch q d t z y) :
    ((d.lcm (q/d):ℕ):ℤ) ∣ x-y := by
  apply Int.natCast_dvd.mpr
  apply Nat.lcm_dvd <;> apply Int.natCast_dvd.mp
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub hx.1 hy.1
  · simpa only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using dvd_sub hx.2 hy.2

theorem branch_residue (hq : 0 < q) (hd : d ∈ q.divisors)
    (hx : branch q d t z x) (hy : branch q d t z y) :
    x % (step q:ℤ) = y % (step q:ℤ) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  exact dvd_trans (Int.natCast_dvd_natCast.mpr
    (step_lcm hq (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1))) (branch_gap hx hy)

/-- Lemma 2.2, fixed value. The number of classes is bounded by the ordinary
divisor count, also at powers of two. -/
theorem root_classes (hq : 0 < q) (ha : IsCoprime (q:ℤ) a)
    (h : ∀ x ∈ s, (q:ℤ) ∣ a*x*(x-t)-c) :
    (s.image fun x => x % (step q:ℤ)).card ≤ q.divisors.card := by
  by_cases hn : s.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let r : ℤ → ℤ := fun x => x % (step q:ℤ)
    have he (u) (hu : u ∈ s.image r) :
        ∃ d ∈ q.divisors, ∃ x, branch q d t z x ∧ r x = u := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨d,hd,hb⟩ := branch_exists hq ha (h x hx) (h z hz)
      exact ⟨d,hd,x,hb,rfl⟩
    choose! f hf hr using he
    refine card_le_card_of_injOn f (fun u hu => hf u hu) ?_
    intro u hu v hv hg
    obtain ⟨x,hx,h1⟩ := hr u hu
    obtain ⟨y,hy,h2⟩ := hr v hv
    rw [← h1,← h2]
    rw [hg] at hx
    exact branch_residue hq (hf v hv) hx hy
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem branch_discriminant (hd : d ∣ q) (hb : branch q d t z x)
    (hz : (q:ℤ) ∣ a*z*(z-t)-c) :
    ((d.gcd (q/d):ℕ):ℤ)^2 ∣ a*t^2+4*c := by
  let g := d.gcd (q/d)
  have he : (g:ℤ) ∣ 2*z-t := by
    have hu := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d (q/d))) hb.1
    have hv := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d (q/d))) hb.2
    rw [show 2*z-t = (x+z-t)-(x-z) by ring]
    exact dvd_sub hv hu
  have hg : g^2 ∣ q := by
    have hh := mul_dvd_mul (Nat.gcd_dvd_left d (q/d)) (Nat.gcd_dvd_right d (q/d))
    rwa [Nat.mul_div_cancel' hd,← sq] at hh
  have hh : (g:ℤ)^2 ∣ (q:ℤ) := by exact_mod_cast hg
  rw [show a*t^2+4*c = a*(2*z-t)^2-4*(a*z*(z-t)-c) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 2) _)
    (dvd_mul_of_dvd_right (dvd_trans hh hz) _)

end
end
end Collisions.Fibre
