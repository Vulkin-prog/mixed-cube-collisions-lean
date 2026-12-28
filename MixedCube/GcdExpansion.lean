module

public import MixedCube.ControlledRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite expansion of an initial segment of the gcd -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

theorem ds_card (w : Stage) : ((ds w.a).card:ℝ) ≤ w.x :=
  w.budget.tau w.a.natAbs (by simpa using w.a_le.trans (w.ymono (by decide : 4 ≤ 20)))

theorem exact_divisor (ha : a ≠ 0) (hg : 0 < k₀) (hga : k₀ ∣ a.natAbs) (hd : 0 < d₀) :
    (if k₀ = d₀ then (1:ℂ) else 0) =
      ∑ i ∈ ds a, if d₀*i ∣ k₀ then mu i else 0 := by
  by_cases hh : d₀ ∣ k₀
  · have hp := Nat.div_pos (Nat.le_of_dvd hg hh) hd
    have hf : (ds a).filter (fun i => d₀*i ∣ k₀) = (k₀/d₀).divisors := by
      ext i
      rw [mem_filter,ds,Nat.mem_divisors,Nat.mem_divisors,
        and_iff_left hp.ne',Nat.dvd_div_iff_mul_dvd hh]
      exact ⟨And.right,fun h => ⟨⟨dvd_trans (dvd_mul_left ..) (dvd_trans h hga),
        Int.natAbs_ne_zero.mpr ha⟩,h⟩⟩
    rw [← sum_filter,hf]
    unfold mu
    rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
    simp only [Nat.div_eq_iff_eq_mul_left hd hh,one_mul]
    split <;> simp
  rw [ite_eq_right (show k₀ ≠ d₀ by rintro rfl;exact hh (dvd_refl _)),sum_eq_zero]
  exact fun i _ => ite_eq_right fun h => hh (dvd_trans (dvd_mul_right ..) h)

def selection (w : Stage) := ((ds w.a).filter fun d : ℕ => (d:ℝ) ≤ w.A) ×ˢ ds w.a

theorem gcd_selected (w : Stage) (m : ℕ) :
    (if (((m:ℤ).gcd w.a:ℝ) ≤ w.A) then (1:ℂ) else 0) =
      ∑ i ∈ selection w, if (i.1*i.2:ℤ) ∣ w.a ∧ i.1*i.2 ∣ m then mu i.2 else 0 := by
  let k := (m:ℤ).gcd w.a
  have hp : 0 < k := Int.gcd_pos_of_ne_zero_right _ w.ne
  have hd : k ∣ w.a.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_right ..)
  have he (d i : ℕ) : ((d*i:ℤ) ∣ w.a ∧ d*i ∣ m) ↔ d*i ∣ k := by
    rw [← Nat.cast_mul]
    exact ⟨fun h => Int.dvd_gcd (Int.natCast_dvd_natCast.mpr h.2) h.1,
      fun h => ⟨dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_right ..),
        Int.natCast_dvd_natCast.mp (dvd_trans (Int.natCast_dvd_natCast.mpr h)
        (Int.gcd_dvd_left ..))⟩⟩
  rw [selection,sum_product]
  simp only [he]
  have hi : k ∈ ds w.a := (mem_ds w.ne).mpr (Int.gcd_dvd_right ..)
  refine Eq.trans ?_ (sum_congr rfl fun d h => exact_divisor w.ne hp hd
    (ds_pos (mem_filter.mp h).1))
  rw [sum_filter]
  change (if (k:ℝ) ≤ w.A then (1:ℂ) else 0) = _
  rw [sum_eq_single_of_mem k hi]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

end
end
end Collisions.Bilinear
