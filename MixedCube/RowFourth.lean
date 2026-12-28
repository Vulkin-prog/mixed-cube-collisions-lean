module

public import MixedCube.RowCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The fourth moment of a masked sum at a fixed conductor quotient -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


theorem row_upper (hx : 1 ≤ X) (hD : 2 ≤ D) (hc : 1 ≤ C) (hC : C ≤ D)
    (hu : errorRate C 4 68 ≤ X) (hl : 0 < l) (hk : (l:ℝ) ≤ X)
    (ht : T ≤ X*D^5) (ht' : 0 ≤ T) :
    C^4*(1/l)*(D^16*D^10)^2 + Separate.loss C X 4 * T^4 ≤ D^57/l := by
  have hd : 1 ≤ D := by linarith
  have hp := zero_lt_one.trans_le hx
  have hh := zero_lt_one.trans_le hc
  have hv := zero_lt_one.trans_le hd
  have he : C^4*(1/l)*(D^16*D^10)^2 ≤ D^56/l := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hh.le hC 4) (by positivity : 0 ≤ (1:ℝ)/l)) (sq_nonneg _)) ?_
    exact le_of_eq (by ring)
  have he' : Separate.loss C X 4*T^4 ≤ D^56/l := by
    refine (mul_le_mul (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ X^10))
      (pow_le_pow_left₀ ht' ht 4) (by positivity) (by positivity)).trans ?_
    rw [show X/X^10 * (X*D^5)^4 = D^20/X^5 by field_simp]
    exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 20 ≤ 56))
      (by positivity : 0 ≤ X^5)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hk.trans (by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ 5))))
  refine (add_le_add he he').trans ?_
  rw [← add_div,← two_mul,pow_succ' D 56]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)

include h hC

theorem row_fourth [NeZero p] (hr : r ∈ Icc 1 ⌊B⌋₊) (hl : l ∈ r.divisors) :
    (𝔼 x, ‖rowPart p (input U V a b) X B W Ψ r l x‖^4) ≤ D^57/l := by
  have hv := ((Nat.le_floor_iff (zero_le_one.trans h.size)).mp (mem_Icc.mp hr).2)
  have hk : (l:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hr).1
    (Nat.mem_divisors.mp hl).1)).trans (hv.trans (cut_le h))
  have hs := fourth_bound h.size h.sixth hC.large (zero_le_one.trans hC.fixed)
    (row_icc_pos hr) (divisor_mono hC.div (row_cap hr)) hC.one
    (fun _ _ => price_nn ..) (row_sq h hC hr) (fun _ h₁ => masked_mix h hC hr hl h₁)
  exact hs.trans (row_upper (h.size.trans (cut_le h)) (by linarith [hC.big])
    hC.fixed hC.bound hC.four (Nat.pos_of_mem_divisors hl) hk (row_total h hC hr)
    (sum_nonneg fun _ _ => price_nn ..))

end
end
end Collisions.Mass
