module

public import MixedCube.ProfileCube
public import MixedCube.MomentEstimates
public import KloostermanComplements.LogCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Combining the small and large height estimates in one real factor -/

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


variable [NeZero p]

theorem trivial_eighth (hf : UnitBound F) : gowersNorm 3 F^8 ≤ 1 := by
  rw [← mixed_eighth]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (g := fun _ => (1:ℝ)) fun u _ => ?_).trans_eq (Fintype.expect_const _))
  simp only [amplitudeAt,orient,norm_prod,power_norm]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _)

omit [NeZero p] in
theorem height_room (hb : 1 ≤ B) (hx : B^6 ≤ X) (hX : 10^26 ≤ X)
    (hp : 4000*X ≤ p) (ht : |t| ≤ 100*B) :
    4* |t| * (16000:ℝ)^3 < p := by
  have hh : B^2 ≤ X := (pow_le_pow_right₀ hb (by decide : 2 ≤ 6)).trans hx
  have hs : (10:ℝ)^13*B ≤ X := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow,← pow_mul,sq X]
    exact mul_le_mul hX hh (sq_nonneg _) (by linarith)
  linarith

theorem uniform_height (hv : Interior 16000 8000 F)
    (hD : 10^24 ≤ D) (hl : 1+log p ≤ D) (ht : 4* |t| * (16000:ℝ)^3 < p) :
    gowersNorm 3 (twist t F)^8 * (1+|t|) ≤ D^3 := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have hd : 1 ≤ D := by linarith
  by_cases hh : |t| ≤ 1
  · have hb := trivial_eighth (twist_unit hv.unit t)
    exact (mul_le_mul hb (by linarith : 1+|t| ≤ D) (by positivity) zero_le_one).trans
      (by simpa using pow_le_pow_right₀ hd (by decide : 1 ≤ 3))
  have ht' : 0 < |t| := by linarith
  have hn := log_cube hv ht (abs_pos.mp ht')
  have hs : (1+log p)^2 ≤ D^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hp]) hl _
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1+|t|)).trans ?_
  rw [Mellin.loss,add_mul]
  have h₁ : 2/p*(1+|t|) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<p)]
    linarith
  have h₂ : 16*(9+4*8000)*(1+log p)^2/|t| * (1+|t|) ≤ 1024288*D^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht']
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16*(9+4*8000)))
      (by linarith : 1+|t| ≤ 2*|t|) (by positivity) (by positivity)).trans_eq (by ring)
  exact (add_le_add h₁ h₂).trans (by nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg D)])

end
end
end Collisions.Separate
