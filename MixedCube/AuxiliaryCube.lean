module

public import MixedCube.MixedOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The auxiliary residual and its uniform power saving -/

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

theorem auxiliary_cube (hw : Arc.Windows W Ψ) (m : Margin γ ε δ σ u) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V : ℝ) (a b : ℤ → ℂ),
      Room p X U V γ → Inputs U V a b →
      gowersNorm 3 (convolution p U V a b - Arc.auxiliary p X (X^Arc.beta γ) U V a b W Ψ) ≤ 2*X^(2*δ-σ/8) := by
  filter_upwards [origin_estimate hw m,lemma_5_3 hw m.small] with X hc h₅ p _ U V a b h ha
  have hp := h.root_pos
  obtain ⟨hl,hr⟩ := m.cut h.size
  obtain ⟨hb,hu,_⟩ := h.small_cut hl hr
  obtain ⟨ht,hc'⟩ := hc p U V a b h ha
  obtain ⟨hh,hj⟩ := h₅ p _ _ U V a b (h.ranges ha) hl hb hu
  refine close_cube (G₂ := short p X (X^σ) U V a b Ψ) (by positivity) rfl hc'
    ((mul_le_mul hj ht (gowersNorm_nonneg 1 _) (by positivity)).trans (m.low h.size)) ?_
  exact (le_add_of_nonneg_right (gowersNorm_nonneg 2 _)).trans (hh.trans (m.high h.size))

theorem endpoint_spend (m : Margin γ ε δ σ u) (hx : 1 ≤ X) (hD : 3 ≤ X^δ)
    (hz : 1 ≤ Z) (he : Z ≤ X^sigmaStar γ) :
    2*X^(2*δ-σ/8) + X^δ/eighth Z ≤ X^ε/eighth Z := by
  have hp := zero_lt_one.trans_le hx
  have hh := eighth_pos (zero_lt_one.trans_le hz)
  have he' : eighth Z ≤ X^(sigmaStar γ/8) := by
    refine (Real.rpow_le_rpow (zero_le_one.trans hz) he (by norm_num : 0 ≤ (1/8:ℝ))).trans_eq ?_
    rw [← Real.rpow_mul hp.le]
    congr 1
    ring
  have ha : X^(2*δ-σ/8) * eighth Z ≤ X^(3*δ) := by
    refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ X^(2*δ-σ/8))).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [m.eq,m.small])
  have hb : X^δ ≤ X^(3*δ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith [m.small])
  have hc : 3*X^(3*δ) ≤ X^ε := by
    refine (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ X^(3*δ))).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [m.spend])
  rw [le_div_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne',mul_assoc]
  linarith

end
end
end Collisions.ModelBound
