module

public import MixedCube.LevAtLevel
public import MixedCube.LevReciprocal

/-! # Expand a complete Kloosterman square on its units -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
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
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


def line (S : Finset ℕ) (α : ℕ → ℂ) (t x : ℝ) :=
  ∑ i ∈ S, (α i * logPhase t i) * phase (i*x)

def loc {q : ℕ} (u : (ZMod q)ˣ) : ℝ := -(rep u:ℝ)/q

theorem std_product [NeZero q] (u : (ZMod q)ˣ) (n : ℕ) :
    star (ZMod.stdAddChar ((n:ZMod q)*u.val)) = phase (n * loc u) := by
  have he : (((n:ℤ)*rep u:ℤ):ZMod q) = n*u.val := by simp [rep]
  rw [← he,PrimeVariance.phase_std,← starRingEnd_apply,← PrimeVariance.phase_neg]
  simp only [Int.cast_mul,Int.cast_natCast,loc]
  exact congrArg FreeNumerator.phase (by ring)

theorem raw_expanded [NeZero q] (S : Finset ℕ) (α : ℕ → ℂ) (t : ℝ) :
    rawSquare q S α t = ∑ u : (ZMod q)ˣ,
      line S (fun i => conj (α i)) t (loc u) * line S α t (loc u⁻¹) := by
  simp only [rawSquare,Kloosterman.sum,star_sum,mul_sum]
  simp_rw [sum_comm (s:=S) (t:=univ)]
  refine sum_congr rfl fun u _ => ?_
  rw [line,line,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [AddChar.map_add_eq_mul,star_mul,std_product,std_product]
  ring

def rational (k : ℤ) (d : ℕ) (i : ℕ) := phase (i*(k/(d:ℝ)))

theorem rational_conj (k : ℤ) (d : ℕ) :
    (fun i => conj (rational k d i)) = rational (-k) d := by
  ext1 i
  simp only [rational,Int.cast_neg,neg_div,mul_neg,phase_neg]

end
end
end Collisions.Levels
