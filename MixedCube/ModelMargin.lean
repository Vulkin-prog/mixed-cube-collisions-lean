module

public import MixedCube.ModelRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Parameter choice up to the closed endpoint of Theorem 4.1 -/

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

structure Margin (γ ε δ σ u : ℝ) : Prop where
  positive : 0 < γ
  small : 0 < δ
  spend : 4*δ ≤ ε
  inner : 0 < σ
  eq : σ = sigmaStar γ - δ
  ueq : u = Arc.beta γ / 4 - δ

theorem choose_margin (hg : 0 < γ) (he : 0 < ε) :
    ∃ δ σ u, Margin γ ε δ σ u := by
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min (star_pos hg) (show 0 < ε/4 by positivity))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hδ
  exact ⟨δ,_,_,hg,hd,by linarith,sub_pos.mpr hl,rfl,rfl⟩

namespace Margin

variable (h : Margin γ ε δ σ u) (hx : 1 ≤ X)
include h hx


omit hx in
theorem smaller : σ < sigmaStar γ := by linarith [h.eq,h.small]

omit hx in
theorem threshold : 5*σ < 4*u := by
  linarith [star_room γ h.positive,h.inner,h.smaller,h.ueq,h.eq]

theorem cut : 1 ≤ X^σ ∧ X^σ ≤ X^sigmaStar γ :=
  ⟨Real.one_le_rpow hx h.inner.le,Real.rpow_le_rpow_of_exponent_le hx h.smaller.le⟩

theorem second : X^δ / (X^Arc.beta γ)^(1/4:ℝ) = X^(-u) := by
  rw [← Real.rpow_mul (zero_le_one.trans hx),← Real.rpow_sub (zero_lt_one.trans_le hx)]
  congr 1
  linarith [h.ueq]

theorem mixed :
    (X^(2*δ))^3 * X^(δ-σ/2) ≤ (X^(2*δ-σ/8))^4 := by
  have hp := zero_lt_one.trans_le hx
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith [h.small])

theorem low :
    X^δ * √(X^σ) * X^(-u) ≤ (X^(2*δ-σ/8))^2 := by
  have hp := zero_lt_one.trans_le hx
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith [h.threshold,h.inner,h.small])

theorem high : X^δ / eighth (X^σ) ≤ X^(2*δ-σ/8) := by
  rw [eighth,← Real.rpow_mul (zero_le_one.trans hx),← Real.rpow_sub (zero_lt_one.trans_le hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [h.small])

end Margin

end
end
end Collisions.ModelBound
