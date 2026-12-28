module

public import MixedCube.ShiftedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The Fourier algebra norm and its linear tests -/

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

variable [NeZero p]

theorem cost_sum (I : Finset ι) (V : ι → ZMod p → ℂ) :
    Separate.cost (fun x => ∑ i ∈ I, V i x) ≤ ∑ i ∈ I, Separate.cost (V i) := by
  simp only [Separate.cost,ft_sum]
  exact (sum_le_sum fun _ _ => norm_sum_le _ _).trans_eq (sum_comm)

theorem cost_mul (z : ℂ) (F : ZMod p → ℂ) :
    Separate.cost (fun x => z*F x) = ‖z‖*Separate.cost F := by
  simp only [Separate.cost,ft_mul,norm_mul,mul_sum]

def readSign (F : ZMod p → ℂ) (x : ZMod p) :=
  ∑ ξ, star (wave ξ x) * (star (ft F ξ)/(‖ft F ξ‖:ℂ))

theorem test_sign (F G : ZMod p → ℂ) :
    Peaks.test (readSign F) G = ∑ ξ, ft G ξ * (star (ft F ξ)/(‖ft F ξ‖:ℂ)) := by
  simp only [Peaks.test,readSign,mul_sum,expect_sum_comm,ft,expect_mul,mul_assoc]

theorem sign_le (F G : ZMod p → ℂ) : ‖Peaks.test (readSign F) G‖ ≤ Separate.cost G := by
  rw [test_sign]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ => ?_)
  rw [norm_mul,norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)

theorem sign_eq (F : ZMod p → ℂ) : ‖Peaks.test (readSign F) F‖ = Separate.cost F := by
  have he (z : ℂ) : z * (star z / (‖z‖:ℂ)) = (‖z‖:ℂ) := by
    by_cases hz : z = 0
    · simp [hz]
    rw [← mul_div_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  rw [test_sign]
  simp only [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (sum_nonneg fun _ _ => norm_nonneg _),Separate.cost]

theorem cost_mixture (hK : 0 ≤ K) (h : Mixture {H | Separate.cost H ≤ K} A F) :
    Separate.cost F ≤ A*K := by
  rw [← sign_eq]
  exact h _ _ hK fun G hG => (sign_le F G).trans hG

end
end
end Collisions.Mass
