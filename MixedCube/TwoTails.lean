module

public import MixedCube.LevelDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Sharp upper bounds for both high portions -/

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

variable [NeZero p]

theorem U_sub (F G : ZMod p → ℂ) (j : ℕ) :
    gowersNorm (j+1) (F-G) ≤ gowersNorm (j+1) F + gowersNorm (j+1) G := by
  have he := gowersNorm_add j F (fun x => (-1:ℂ)*G x)
  rw [gowersNorm_const_mul j (-1:ℂ) G] at he
  simpa only [neg_one_mul,norm_neg,norm_one,one_mul,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using he

theorem low_le (hz : 1 ≤ Z) (hb : Z^2 ≤ B) : Z ≤ B :=
  (le_self_pow₀ hz (by decide : (2:ℕ) ≠ 0)).trans hb

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hX : 10^26 ≤ X) (hΨ : Cutoff Ψ D)
    (hz : 1 ≤ Z) (hu : Z^3 ≤ U) (hzB : Z^2 ≤ B)
include h hC hX hΨ hz hu hzB


theorem two_tails :
    gowersNorm 3 (Arc.auxiliary p X B U V a b W Ψ - short p X Z U V a b Ψ) ≤
      D^73/eighth Z ∧
    gowersNorm 3 (Arc.original p X Z U V a b W Ψ - short p X Z U V a b Ψ) ≤
      D^73/eighth Z := by
  have hb := low_le hz hzB
  have h₁ := tail_decay h hC hX hΨ (large_admissible h hC) hz hb
  have h₂ := tail_decay h hC hX hΨ (small_admissible h hC hz hb hu) hz hb
  rw [tail_eq (safe_aux hzB) hC.tests hb,← expansion_auxiliary hC.tests.smooth.continuous] at h₁
  rw [tail_eq safe_constant hC.tests le_rfl,← expansion_original hC.tests.smooth.continuous] at h₂
  exact ⟨h₁,h₂⟩

theorem both_errors :
    gowersNorm 3 (Arc.auxiliary p X B U V a b W Ψ - short p X Z U V a b Ψ) +
    gowersNorm 3 (Arc.auxiliary p X B U V a b W Ψ - Arc.original p X Z U V a b W Ψ) ≤
      3 * D^73/eighth Z := by
  obtain ⟨ha,hb⟩ := two_tails h hC hX hΨ hz hu hzB
  have ht := U_sub (Arc.auxiliary p X B U V a b W Ψ - short p X Z U V a b Ψ)
    (Arc.original p X Z U V a b W Ψ - short p X Z U V a b Ψ) 2
  rw [sub_sub_sub_cancel_right] at ht
  change gowersNorm 3 _ ≤ gowersNorm 3 _ + gowersNorm 3 _ at ht
  rw [mul_div_assoc]
  linarith

end
end
end Collisions.Mass
