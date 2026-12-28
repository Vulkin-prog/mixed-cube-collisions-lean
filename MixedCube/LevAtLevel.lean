module

public import MixedCube.LevTestFourier

/-! # A uniform bound on the ordinary test by its finite frequency sums -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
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

theorem ordinary_le (hy : 0 < Y) (hs : ∀ i ∈ S, 0 < i)
    (ha : 0 ≤ A) (hh : ∀ t : ℝ, ‖rawSquare q₀ S α t‖ ≤ A*(1+|t|)^4) :
    ‖ordinary q₀ Y S α‖ ≤ (q₀:ℝ)⁻¹*A*moment := by
  rw [ordinary_integral hy hs]
  have hb (t : ℝ) :
      ‖twistWeight q₀ Y t * rawSquare q₀ S α (t/2)‖ ≤
        (q₀:ℝ)⁻¹*A*((1+|t|)^4*‖Tests.densityFourierDensity t‖) := by
    rw [twistWeight,norm_mul,norm_mul,unitPhase_norm,mul_one,norm_mul,norm_inv,Complex.norm_natCast]
    have ht : |t/2| ≤ |t| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [abs_nonneg t]
    refine (mul_le_mul_of_nonneg_left ((hh (t/2)).trans (show A*(1+|t/2|)^4 ≤ A*(1+|t|)^4
      by gcongr)) (by positivity)).trans_eq ?_
    ring
  exact (norm_integral_le_of_norm_le (fourth_integrable.const_mul ((q₀:ℝ)⁻¹*A))
    (Eventually.of_forall hb)).trans_eq (integral_const_mul ..)

theorem multiple_count (hN : 0 < N) (hp : 0 < P) (hy : 0 < Y) :
    ((moduli N P Y).card:ℝ) ≤ 100000 * (P*Y/N) := by
  let R := 100000 * (P*Y/N)
  have he : (moduli N P Y).card ≤ (Finset.Icc 1 ⌊R⌋₊).card := by
    refine card_le_card_of_injOn (fun c : ℕ+ => (c:ℕ)) ?_ ?_
    · exact fun _ hc => mem_Icc.mpr ⟨PNat.pos _,Nat.le_floor
        ((mem_sourceExchangeLevels _ _ _ _).mp hc).2⟩
    exact fun _ _ _ _ h => Subtype.ext h
  rw [Nat.card_Icc] at he
  simp only [Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by unfold R;positivity))

theorem multiply_le (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : ∀ i ∈ S, P ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*P)
    (hs₀ : ∀ i ∈ natCarrier S, i ≠ 0) (ha : 0 ≤ A)
    (hh : ∀ c ∈ moduli N P Y, ∀ t : ℝ,
      ‖rawSquare (positive hN*c:ℕ+) S α t‖ ≤ A*(1+|t|)^4) :
    ‖square hN hy (natCarrier S) (natCoefficient α) hs₀‖ ≤
      100000 * moment * A / N := by
  have hy' := zero_lt_one.trans_le hy
  have hm := moment_nn
  rw [at_multiples hN hp hy hs]
  refine (norm_sum_le ..).trans ?_
  have h (c : ℕ+) (hc : c ∈ moduli N P Y) :
      ‖ordinary (positive hN*c) Y S α‖ ≤ (P*Y)⁻¹*A*moment := by
    refine (ordinary_le hy' (fun i hi => by exact_mod_cast hp.trans_le (hs i hi).1)
      ha (hh c hc)).trans ?_
    have he := ((mem_sourceExchangeLevels _ _ _ _).mp hc).1
    have hu : P*Y ≤ ((positive hN*c:ℕ+):ℝ) := by
      change P*Y ≤ ((N * c:ℕ):ℝ)
      rw [Nat.cast_mul,mul_comm (N:ℝ)]
      exact ((div_lt_iff₀ (by positivity)).mp he).le
    gcongr
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (multiple_count hN hp hy') (by positivity)).trans_eq
    (by field_simp)

end
end
end Collisions.Levels
