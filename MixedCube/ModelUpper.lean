module

public import MixedCube.AuxiliaryCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Upper bound of Theorem 4.1 on any cyclic group of the required size -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube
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

def UpperAt (p : ℕ) [NeZero p] (X Z U V ε : ℝ) (W Ψ : ℝ → ℂ) :=
  ∀ a b, Inputs U V a b →
    gowersNorm 3 (convolution p U V a b - Arc.original p X Z U V a b W Ψ) ≤ X^ε/eighth Z ∧
    gowersNorm 3 (convolution p U V a b - short p X Z U V a b Ψ) ≤ X^ε/eighth Z ∧
    Separate.cost (short p X Z U V a b Ψ) ≤ X^ε*√Z

theorem upper (hw : Arc.Windows W Ψ) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V Z : ℝ),
      Room p X U V γ → 1 ≤ Z → Z ≤ X^sigmaStar γ → UpperAt p X Z U V ε W Ψ := by
  obtain ⟨δ,σ,u,m⟩ := choose_margin hg he
  filter_upwards [auxiliary_cube hw m,lemma_5_3 hw m.small,
    (tendsto_rpow_atTop m.small).eventually (eventually_ge_atTop 3)] with
    X h₁ h₂ h₃ p _ U V Z h hz hr a b ha
  obtain ⟨hb,hu,_⟩ := h.small_cut hz hr
  obtain ⟨ht,hc⟩ := h₂ p _ _ U V a b (h.ranges ha) hz hb hu
  obtain ⟨hh,hg'⟩ := upper_pair (h₁ p U V a b h ha) ht
  have he' := endpoint_spend m h.size h₃ hz hr
  exact ⟨hg'.trans he',hh.trans he',hc.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h.size (by linarith [m.spend,m.small]))
    (Real.sqrt_nonneg _))⟩

end
end
end Collisions.ModelBound
