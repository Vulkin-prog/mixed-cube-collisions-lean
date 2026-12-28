module

public import MixedCube.LevRates
public import MixedCube.LevCollect

/-! # A Weil bound with a common-divisor constraint for one argument -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight PairPrimeMoment
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}
open Finset
open IntervalMean (logPhase logPhase_norm unitPhase unitPhase_norm)
variable {x y : ℝ} {a₃ k₃ : ℤ}
variable {w : MixedModulus u v} {minus : Bool}
variable {r i : ℕ} {a₄ : ℤ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ} {I₁ I₂ : Finset ℕ}
    {B F M G : ℝ}
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


open FreeNumerator.Kl (estermann common bound K)
open Complements.Central (tau)

theorem weil [NeZero q] (a b : ℤ) :
    ‖Kloosterman.sum q a b‖ ≤ tau q * Real.sqrt q * Real.sqrt (common q b a) :=
  estermann q b a

theorem weil_nat [NeZero q] (i j : ℕ) :
    ‖Kloosterman.sum q i j‖ ≤ tau q * Real.sqrt q * Real.sqrt (Nat.gcd q i) := by
  have he := weil (q:=q) (i:ℤ) j
  simp only [Int.cast_natCast] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_))
    (by unfold tau; positivity))
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i (NeZero.pos _))
  apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
  simpa using (Nat.gcd_dvd_right q _).trans (Int.natCast_dvd.mp (Int.gcd_dvd_right (j:ℤ) i))

theorem weil_raw [NeZero q] (hz : tau q ≤ Z)
    (hc : ∀ i ∈ S, α i ≠ 0 → (Nat.gcd q i:ℝ) ≤ B)
    (ha : ∑ i ∈ S, ‖α i‖ ≤ A) (s t : ℝ) :
    ‖rawSquare q S (scaled α s) t‖ ≤ Z * Real.sqrt q * Real.sqrt B * A^2 := by
  have hn : 0 ≤ Z := (Nat.cast_nonneg _).trans hz
  have hh : 0 ≤ ∑ i ∈ S, ‖α i‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh ha 2) (by positivity))
  rw [sq,sum_mul_sum]
  simp_rw [mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => (norm_sum_le ..).trans
    (sum_le_sum fun j _ => ?_))
  simp only [norm_mul,norm_star,starRingEnd_apply,scaled_norm,logPhase_norm,mul_one]
  rw [mul_comm (‖α i‖ * ‖α j‖)]
  by_cases he : α i = 0
  · simp [he]
  refine mul_le_mul_of_nonneg_right ((weil_nat i j).trans ?_) (by positivity)
  have := hc i hi he
  gcongr

end
end
end Collisions.Levels
