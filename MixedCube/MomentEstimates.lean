module

public import MixedCube.AuxiliaryFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Lemma 5.1 for real cutoffs and arbitrary choices of the small-box heights -/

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


def Assertions (p : ℕ) [NeZero p] (X B U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  (∀ r ∈ Icc 1 ⌊B⌋₊,
    (∑ d ∈ Icc 1 ⌊B/r⌋₊, price (input U V a b) W B r d ^ 2) ≤ X^ε) ∧
  (𝔼 x, ‖Arc.auxiliary p X B U V a b W Ψ x‖^4) ≤ X^ε ∧
  (∀ Z : ℝ, 1 ≤ Z → Z ≤ B → Z^3 ≤ U → ∀ r ∈ Icc 1 ⌊Z⌋₊, ∀ τ : ℕ → ℝ,
    (∑ d ∈ Icc 1 ⌊Z/r⌋₊, ∑ f ∈ group d, ∫ t in Mellin.window (100*Z),
      ‖weight (input U V a b) W (τ d) (r,f) t‖) ≤ X^ε/√(r:ℝ))

theorem assertions [NeZero p] (h : Arc.Ranges p X B U V a b)
    (hC : Costs p X B C D W Ψ) (he : D^65 ≤ X^ε) : Assertions p X B U V ε a b W Ψ := by
  refine ⟨fun r hr => (row_sq h hC hr).trans ((pow_le_pow_right₀ hC.one
    (by decide : 10 ≤ 65)).trans he),(main_fourth h hC).trans he,?_⟩
  intro Z hz hb hu r hr τ
  have hh := small_mass h hz hu hr hC.tests.smooth.continuous hC.sup
    (divisor_mono hC.div (Nat.floor_mono hb)) τ
  have hp : 0 < r := (mem_Icc.mp hr).1
  simp only [massAt,← mul_sum,amount] at hh
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hh.trans (hC.pay.trans ((pow_le_pow_right₀ hC.one (by decide : 5 ≤ 65)).trans he))

/-- The small-box assertion specializes to the variable length 100B/(rd)
and to the constant length 100Z. The fourth moment itself has a subpower bound. -/
theorem lemma_5_1 (hw : Arc.Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B U V : ℝ) (a b : ℤ → ℂ),
      Arc.Ranges p X B U V a b → Assertions p X B U V ε a b W Ψ := by
  obtain ⟨C,h⟩ := cost_eventually hw (show 0 < ε/65 by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hh hx p _ B U V a b hr
  apply assertions hr (hh p B U V a b hr)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact le_of_eq (by norm_num)

end
end
end Collisions.Mass
