module

public import MixedCube.ArcLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Poisson summation at the displaced, linearized frequency -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


def plateau (W : ℝ → ℂ) := ∀ t : ℝ, |t| ≤ 1/4 → W t = 1

def linear (g : 𝓢(ℝ, ℂ)) (T y θ : ℝ) (h : ℤ) := flatSample g T y h * additive (θ*h)

theorem displaced (hw : WindowTest w₀) (hP : plateau w₀)
    (ht : 0 < T) (hy : 2*T ≤ y) (hθ : y/T * |θ| ≤ 1/4) :
    ∑' h : ℤ, linear (𝓕 w₀) T y θ h = 1 := by
  have hp : 2 ≤ y/T := (le_div_iff₀ ht).mpr hy
  have hq : 0 < y/T := by linarith
  have he := PrimeVariance.Smooth.poisson w₀ hq θ
  rw [tsum_eq_single 0] at he
  · rw [Int.cast_zero,add_zero,hP _ (by rwa [abs_mul,abs_of_pos hq])] at he
    refine Eq.trans (tsum_congr fun j => ?_) he.symm
    rw [linear,flatSample,inv_div,show (j:ℝ)/(y/T) = T*j/y by
      have hy' : 0 < y := by linarith
      field_simp, mul_comm θ]
    rfl
  · intro j hj
    by_contra hn
    have hu := hw.support _ hn
    have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| from abs_pos.mpr hj)
    have hh := abs_sub (y/T*(θ+j)) (y/T*θ)
    rw [show y/T*(θ+j)-y/T*θ=y/T*j by ring,abs_mul,abs_of_pos hq] at hh
    have hk : |y/T*θ| ≤ 1/4 := by rwa [abs_mul,abs_of_pos hq]
    linarith [le_mul_of_one_le_right hq.le hj']

theorem linear_sum (g : 𝓢(ℝ, ℂ)) (ht : 0 < T) (hy : 0 < y) (θ : ℝ) :
    Summable (linear g T y θ) := by
  refine Summable.of_norm ?_
  simp only [linear,norm_mul,additive_norm,mul_one]
  exact (flat_sum g ht hy).norm

end
end
end Collisions.Arc
