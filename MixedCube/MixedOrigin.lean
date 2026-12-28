module

public import MixedCube.ModelMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The original convolution at the auxiliary residual -/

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

theorem twice_small (h : 2 ≤ X^δ) (hx : 1 ≤ X) : 2*X^δ ≤ X^(2*δ) := by
  rw [two_mul δ,Real.rpow_add (zero_lt_one.trans_le hx)]
  exact mul_le_mul_of_nonneg_right h (by linarith)

theorem origin_fourth (hw : Arc.Windows W Ψ) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (γ U V : ℝ) (a b : ℤ → ℂ),
      Room p X U V γ → Inputs U V a b →
      Fourth (convolution p U V a b - Arc.auxiliary p X (X^Arc.beta γ) U V a b W Ψ) (X^(2*δ)) := by
  filter_upwards [Mass.lemma_5_1 hw hd,Cube.eventual_setup hd] with
    X h₁ hs p _ γ U V a b h ha
  have hr := h.ranges ha
  have hh := hs U V p h.prod.symm h.first h.order h.lo h.hi
  have hc := convolution_fourth hh.mp hh.np (by linarith [hh.lo,hh.b.scale] : 4*(U*V) < p)
    hh.b hh.powers ha.1 ha.2
  have ht := (h₁ p _ U V a b hr).2.1
  have hJ : Fourth (Arc.auxiliary p X (X^Arc.beta γ) U V a b W Ψ) (X^δ) :=
    ht.trans (le_self_pow₀ hh.b.one (by decide : (4:ℕ) ≠ 0))
  exact (fourth_sub hc hJ).trans (pow_le_pow_left₀ (by linarith [hh.b.one])
    (twice_small (by linarith [hh.big]) h.size) 4)

theorem origin_estimate (hw : Arc.Windows W Ψ) (m : Margin γ ε δ σ u) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V : ℝ) (a b : ℤ → ℂ),
      Room p X U V γ → Inputs U V a b →
      let F := convolution p U V a b - Arc.auxiliary p X (X^Arc.beta γ) U V a b W Ψ
      gowersNorm 2 F ≤ X^(-u) ∧
        ‖insertAt 3 (convolution p U V a b) F‖ ≤ (X^(2*δ-σ/8))^4*gowersNorm 3 F^4 := by
  filter_upwards [origin_fourth hw m.small,Arc.lemma_5_2 hw m.small,
    proposition_4_2 m.inner m.smaller m.threshold m.small] with X hc h₂ h₄ p _ U V a b h ha
  let F := convolution p U V a b - Arc.auxiliary p X (X^Arc.beta γ) U V a b W Ψ
  have ht : gowersNorm 2 F ≤ X^(-u) :=
    (h₂ p _ U V a b (h.ranges ha)).2.trans_eq (m.second h.size)
  have he := Real.one_le_rpow h.size (by have := m.small;positivity : 0 ≤ 2*δ)
  have hp := zero_lt_one.trans_le he
  have hu := h₄ U V p a b (attenuate (X^(2*δ)) F) h.prod.symm h.left h.order h.lo h.hi
    ha.1 ha.2 (fourth_unit (hc p γ U V a b h ha) hp) ((attenuate_two he F).trans ht)
  exact ⟨ht,(scale_bound hp F _ hu).trans
    (mul_le_mul_of_nonneg_right (m.mixed h.size) (by positivity))⟩

end
end
end Collisions.ModelBound
