module

public import MixedCube.NearbyRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The cost of shared divisors over all positive integer gaps -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {V : ℝ} {S : Finset ℤ} {d q : ℕ} {t : ℤ}

theorem lengths_card (hv : 0 ≤ V) : ((lengths V).card:ℝ) ≤ V := by
  rw [lengths,Int.card_Ioc,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hv)]
  exact Int.floor_le V

theorem divisor_multiples (hd : 0 < d) (hv : 0 ≤ V)
    (hs : ∀ i ∈ S, i ∈ lengths V) (he : ∀ i ∈ S, (d:ℤ) ∣ i) :
    (S.card:ℝ)*d ≤ V := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← le_div_iff₀ hp]
  refine le_trans (Nat.cast_le.mpr ?_) (lengths_card (div_nonneg hv hp.le))
  have hh (i : ℤ) (hi : i ∈ S) : (i/d)*(d:ℤ) = i := Int.ediv_mul_cancel (he i hi)
  refine card_le_card_of_injOn (fun i : ℤ => i/d) ?_ ?_
  · intro i hi
    have hc : ((i/d:ℤ):ℝ)*d = i := by exact_mod_cast hh i hi
    obtain ⟨hl,hu⟩ := mem_lengths.mp (hs i hi)
    have ht : 0 < ((i/d:ℤ):ℝ) := pos_of_mul_pos_left (by rw [hc];exact_mod_cast hl) hp.le
    exact mem_lengths.mpr ⟨by exact_mod_cast ht,(le_div_iff₀ hp).mpr (hc.trans_le hu)⟩
  · intro i hi j hj he
    exact (hh i hi).symm.trans ((congrArg (· * (d:ℤ)) he).trans (hh j hj))

theorem sum_gcd (hd : 0 < d) (hv : 0 ≤ V) :
    ∑ i ∈ lengths V, (Nat.gcd i.natAbs d:ℝ) ≤ d.divisors.card*V := by
  let f (i : ℤ) := Nat.gcd i.natAbs d
  have hf (i : ℤ) (_ : i ∈ lengths V) : f i ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩
  rw [← sum_fiberwise_of_maps_to hf]
  refine (sum_le_sum (g := fun _ => V) ?_).trans_eq (by simp)
  intro k hk
  let A := (lengths V).filter fun i => f i = k
  have he : (∑ i ∈ A, (f i:ℝ)) = A.card*(k:ℝ) := by
    refine (sum_congr rfl (g := fun _ => (k:ℝ)) (fun _ hi =>
      congrArg Nat.cast (mem_filter.mp hi).2)).trans (by simp [A])
  refine he.trans_le (divisor_multiples (Nat.pos_of_mem_divisors hk) hv
    (fun _ hi => (mem_filter.mp hi).1) ?_)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)

theorem shared_factor (hp : 0 < q) (hd : 0 < d) (ht : d ∣ grid t q) :
    Real.sqrt d ≤ (Nat.gcd t.natAbs d:ℝ)*Real.sqrt q := by
  have hg : d ∣ Nat.gcd t.natAbs d*q := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd ht (dvd_mul_right ..)
  have he := Nat.gcd_pos_of_pos_right t.natAbs hd
  have hh := Nat.le_of_dvd (mul_pos he hp) hg
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hh.trans (Nat.mul_le_mul_right q (le_self_pow₀ (show 1 ≤ Nat.gcd t.natAbs d from he) (by decide)))

end
end
end Collisions.Graph
