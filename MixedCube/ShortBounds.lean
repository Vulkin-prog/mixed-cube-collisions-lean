module

public import MixedCube.ShortCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Lemma 5.3 with a uniform cut and subpower losses -/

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

def LowBounds (p : ℕ) [NeZero p] (X B Z U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  gowersNorm 3 (Arc.auxiliary p X B U V a b W Ψ - short p X Z U V a b Ψ) +
    gowersNorm 3 (Arc.auxiliary p X B U V a b W Ψ - Arc.original p X Z U V a b W Ψ) ≤
      X^ε/eighth Z ∧
  Separate.cost (short p X Z U V a b Ψ) ≤ X^ε*√Z

theorem lemma_5_3 (hw : Arc.Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B Z U V : ℝ) (a b : ℤ → ℂ),
      Arc.Ranges p X B U V a b → 1 ≤ Z → Z^2 ≤ B → Z^3 ≤ U →
      LowBounds p X B Z U V ε a b W Ψ := by
  have he' : 0 < ε/74 := by positivity
  obtain ⟨C,h⟩ := cost_eventually hw he'
  filter_upwards [h,eventual_cutoff hw he',first_eventually hw he',
    eventually_ge_atTop (10^26:ℝ)] with X hh hΨ hS hX p _ B Z U V a b hr hz hb hu
  have hC := hh p B U V a b hr
  have hD : (X^(ε/74))^74 = X^ε := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X)]
    norm_num
  have hn := hC.pos
  refine ⟨(both_errors hr hC hX hΨ hz hu hb).trans
    (div_le_div_of_nonneg_right ?_ (eighth_pos (zero_lt_one.trans_le hz)).le),
    (short_cost hr hC (hS p hr.lo) hz (low_le hz hb) hu).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hC.one (by decide : 8 ≤ 74)).trans_eq hD)
      (Real.sqrt_nonneg _))⟩
  exact (mul_le_mul_of_nonneg_right (show 3 ≤ X^(ε/74) by linarith [hC.big])
    (by positivity)).trans_eq ((by ring : X^(ε/74)*(X^(ε/74))^73 = (X^(ε/74))^74).trans hD)

end
end
end Collisions.Mass
