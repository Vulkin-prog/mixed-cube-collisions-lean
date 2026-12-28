module

public import MixedCube.LevAtLevel
public import MixedCube.LevReciprocal

/-! # From complete-sum bounds to a spectral column estimate -/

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


def envelope (N : ℕ) (P Y A B : ℝ) :=
  (Real.exp 301000+16*regularCost Y)*(1+P/N)*A+16*(100000*moment*B/N)

theorem seg_pos (hp : 0 < P) (hs : Segment P S) (i : ℕ) (hi : i ∈ S) : 0 < i :=
  by exact_mod_cast hp.trans ((mem_box hp.le).mp (hs.sub hi)).1

theorem paid (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : S ⊆ box P)
    (hA : ∑ i ∈ S, ‖α i‖^2 ≤ A) (he : 0 ≤ E)
    (hh : ∀ c ∈ moduli N P Y, ∀ t : ℝ,
      ‖rawSquare (positive hN*c:ℕ+) S α t‖ ≤ E*(1+|t|)^4) :
    Ticket hN P Y (natCarrier S) (natCoefficient α) (envelope N P Y A E) := by
  have hh' (i : ℕ) (hi : i ∈ S) := (mem_box hp.le).mp (hs hi)
  have hn : ∀ i ∈ S, 0 < i := fun i hi => by exact_mod_cast hp.trans (hh' i hi).1
  refine Ticket.of_square hN hp hy (nat_pos hn)
    (natCarrier_length S fun i hi => (hh' i hi).2) ?_ ?_
  · simpa only [coefficientMass,natCoefficient_energy] using hA
  exact multiply_le hN hp hy (fun i hi => ⟨(hh' i hi).1.le,(hh' i hi).2⟩)
    (natCarrier_nonzero S hn) he hh

theorem modulus_high (hN : 0 < N) (hc : c₀ ∈ moduli N P Y) :
    ((positive hN*c₀:ℕ+):ℝ) ≤ 100000 * (P*Y) := by
  have hh := ((mem_sourceExchangeLevels _ _ _ _).mp hc).2
  change ((N*c₀:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N) using 1
  field_simp

end
end
end Collisions.Levels
