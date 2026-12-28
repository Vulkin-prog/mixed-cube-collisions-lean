module

public import MixedCube.LevelMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Uniform eighth-root decay of the high portion -/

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

variable {E₀ : ℕ → ℕ → Set ℝ} {w₁ : ℕ → ℕ → ℝ}


def eighth (Z : ℝ) := Z^(1/8:ℝ)

theorem eighth_pow (hz : 0 ≤ Z) : eighth Z ^ 8 = Z := by
  rw [eighth,← Real.rpow_mul_natCast hz]
  norm_num

theorem eighth_pos (hz : 0 < Z) : 0 < eighth Z := Real.rpow_pos_of_pos hz _

theorem tail_charge (hD : 2 ≤ D) (hX : 1 ≤ X) (hz : 1 ≤ Z) (hu : Z ≤ X)
    (he : errorRate C 8 68 ≤ X) :
    D^23/Z*(D^256*D^24)^2 + Separate.loss C X 8 * (X*D^6)^8 ≤ (D^73/eighth Z)^8 := by
  have hd : 1 ≤ D := by linarith
  have hp := zero_lt_one.trans_le hd
  have ht := zero_lt_one.trans_le hX
  have hz' := zero_lt_one.trans_le hz
  have hh : Separate.loss C X 8 * (X*D^6)^8 ≤ D^583/Z := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he
      (by positivity : 0 ≤ X^10)) (by positivity : 0 ≤ (X*D^6)^8)).trans ?_
    rw [show X/X^10 * (X*D^6)^8 = D^48/X by field_simp]
    exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 48 ≤ 583)) ht.le).trans
      (div_le_div_of_nonneg_left (by positivity) hz' hu)
  refine (add_le_add le_rfl hh).trans ?_
  rw [show D^23/Z*(D^256*D^24)^2 = D^583/Z by ring,← add_div,← two_mul,
    div_pow,eighth_pow hz'.le,← pow_mul]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ D^583)).trans_eq (by ring)) hz'.le

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hX : 10^26 ≤ X) (hΨ : Cutoff Ψ D)
    (hA : Admissible (input U V a b) W A B D τ)
include h hC hX hΨ hA


theorem tail_decay [NeZero p] (hz : 1 ≤ Z) (hu : Z ≤ B) :
    gowersNorm 3 (synthesis p (input U V a b) X A τ W Ψ (tail Z τ)) ≤
      D^73/eighth Z := by
  have hh := eighth_pos (zero_lt_one.trans_le hz)
  have he := hC.pos
  exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    ((tail_moment h hC hX hΨ hA hz).trans (tail_charge (by linarith [hC.big])
      (h.size.trans (cut_le h)) hz (hu.trans (cut_le h)) hC.eight))

end
end
end Collisions.Mass
