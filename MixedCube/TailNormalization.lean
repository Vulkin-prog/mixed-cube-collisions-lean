module

public import MixedCube.HeightCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Paying a fourth root of the conductor quotient in the coefficient mass -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts LocalCube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {χ : DirichletCharacter ℂ d} {V₀ : ZMod q → ℂ} {χ₀ : Frequency} {s : Band}


def fee (r : ℕ) := √(√(r:ℝ))

theorem fee_one {r : ℕ} (hr : 0 < r) : 1 ≤ fee r := by
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hh)

theorem fee_sq (r : ℕ) : fee r ^ 2 = √(r:ℝ) := Real.sq_sqrt (by positivity)
theorem fee_four (r : ℕ) : fee r ^ 4 = (r:ℝ) := by
  rw [show 4 = 2*2 from rfl,pow_mul,fee_sq,Real.sq_sqrt (by positivity)]

def rescaled (V : ZMod q → ℂ) (r : ℕ) (x : ZMod q) :=
  ((fee r:ℂ)⁻¹)*V x

variable [NeZero q]

theorem Pure.shrink {r : ℕ} (hv : Pure B 1 k V₀) (hr : 0 < r) :
    Pure B 1 k (rescaled V₀ r) := by
  have he (ξ : ZMod q) : ft (rescaled V₀ r) ξ = ((fee r:ℂ)⁻¹) * ft V₀ ξ :=
    ft_mul _ _ _
  have hn := fee_one hr
  have hh (ξ : ZMod q) (h : ft (rescaled V₀ r) ξ ≠ 0) : ft V₀ ξ ≠ 0 := by
    rw [he] at h
    exact right_ne_zero_of_mul h
  refine ⟨⟨?_,fun ξ h => hv.order _ (hh ξ h)⟩,fun ξ h => hv.level _ (hh ξ h)⟩
  refine le_trans (sum_le_sum ?_) hv.mass
  intro ξ _
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hn)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)

theorem rescale_cube (V : ZMod q → ℂ) (r : ℕ) :
    gowersNorm 3 (rescaled V r)^8 = gowersNorm 3 V^8 / (r:ℝ)^2 := by
  have hh : 0 ≤ fee r := Real.sqrt_nonneg _
  unfold rescaled
  rw [scale_eighth,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh,inv_pow,
    show 8 = 4*2 from rfl,pow_mul (fee r),fee_four,inv_mul_eq_div]

theorem normalized_cube [NeZero (levelOf s)] (h : levelOf s ∣ q) (hr : 0 < s.1)
    (hr' : (s.1.divisors.card:ℝ) ≤ D) (hd : (s.2.modulus.divisors.card:ℝ) ≤ D) :
    gowersNorm 3 (rescaled (periodicProfile h) s.1)^8 ≤ 4*D^11/((s.1:ℝ)^2*s.2.modulus) := by
  rw [rescale_cube]
  exact (div_le_div_of_nonneg_right (profile_cube h hr hr' hd) (sq_nonneg _)).trans_eq
    (by ring)

end
end
end Collisions.Separate
