module

public import MixedCube.PeriodMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Simultaneous lower bounds from one pair of coefficient sequences -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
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

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

theorem separate_test (G G₁ G₂ : ZMod p → ℂ) (ha : 1/128000 ≤ ‖Peaks.test G G₁‖)
    (hb : ‖Peaks.test G G₂‖ ≤ 1/256000) : 1/256000 ≤ ‖Peaks.test G (G₁-G₂)‖ := by
  have he : Peaks.test G (G₁-G₂) = Peaks.test G G₁ - Peaks.test G G₂ := by
    simp only [Peaks.test,Pi.sub_apply,sub_mul,expect_sub_distrib]
  rw [he]
  exact le_trans (by linarith) (norm_sub_norm_le _ _)

theorem constant_lower (hz : 1 ≤ Z) (hq : (q:ℝ) ≤ 4*Z)
    (hf : early F) (hv : UnitBound v)
    (he : 1/256000 ≤ ‖Peaks.test (observed p v) F‖) :
    (1/512000)/eighth Z ≤ gowersNorm 3 F := by
  have hp := zero_lt_one.trans_le hz
  have ht := eighth_pos hp
  have hn := gowersNorm_nonneg 2 F
  rw [div_le_iff₀ ht]
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (mul_nonneg hn ht.le)
  rw [mul_pow,eighth_pow hp.le]
  have hu := (pow_le_pow_left₀ (by norm_num) he 8).trans (period_detect hf hv)
  have hc := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ gowersNorm 3 F^8)
  linarith only [hu,hc]

variable {E : ℕ → ℕ → Set ℝ}
variable [Fact q.Prime]
namespace Quiet

variable (h : Quiet p q X Z D Ψ v)
include h


theorem lower_part (hc : Priced Y W Z D) (hw : Continuous W)
    (he : ∀ r ∈ Icc 1 ⌊Z⌋₊, ∀ d ∈ Icc 1 ⌊Z/r⌋₊,
      MeasurableSet (E r d) ∧ E r d ⊆ Mellin.window (100*Z))
    (hf : early F) (ha : 1/128000 ≤ ‖Peaks.test (observed p v) F‖) :
    (1/512000)/eighth Z ≤ gowersNorm 3 (F - Mass.synthesis p Y X Z (fun _ => 100*Z) W Ψ E) :=
  constant_lower h.size h.upper (early_sub hf (h.part_early Y W E)) h.test
    (separate_test _ _ _ ha (h.part_test hc hw he))

theorem lower_both (hc : Priced (input U V a b) W Z D) (hw : Arc.Windows W Ψ)
    (hf : early F) (ha : 1/128000 ≤ ‖Peaks.test (observed p v) F‖) :
    (1/512000)/eighth Z ≤ gowersNorm 3 (F - Arc.original p X Z U V a b W Ψ) ∧
    (1/512000)/eighth Z ≤ gowersNorm 3 (F - short p X Z U V a b Ψ) := by
  have hs : short p X Z U V a b Ψ =
      Mass.synthesis p (input U V a b) X Z (fun _ => 100*Z) W Ψ (keep Z) :=
    funext fun _ => (short_eq safe_constant hw.flat le_rfl ..).symm
  rw [hs,expansion_original hw.smooth.continuous]
  exact ⟨h.lower_part hc hw.smooth.continuous (fun _ _ _ _ => ⟨measurableSet_Icc,Set.Subset.rfl⟩)
    hf ha,h.lower_part hc hw.smooth.continuous (fun r hr d hd =>
      ⟨measurable_keep ..,safe_keep safe_constant (mem_Icc.mp hr).1 (mem_Icc.mp hd).1⟩) hf ha⟩

end Quiet

end
end
end Collisions.ModelBound
