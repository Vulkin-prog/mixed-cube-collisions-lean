module

public import MixedCube.PeriodError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform bounds for all smooth frequencies at a short cutoff -/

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

structure Quiet (p q : ℕ) [NeZero p] [NeZero q] (X Z D : ℝ) (Ψ : ℝ → ℂ) (v : ZMod q → ℂ) : Prop where
  large : 256000 ≤ D
  size : 1 ≤ Z
  top : Z ≤ D
  dim : D^10 ≤ X
  lo : 4000*X ≤ p
  sep : Z < q
  upper : (q:ℝ) ≤ 4*Z
  test : UnitBound v
  zero : ∑ z, v z = 0
  regular : ∀ t : ℝ, Separate.Sample X D ((1+|t|)/X) 1 (archTerm p X Ψ t)

theorem wave_bound [NeZero k] (w : ZMod k → ℂ) (y : ZMod k) : ‖w y‖ ≤ Separate.cost w := by
  conv_lhs => rw [← Spectrum.inversion w y]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [Separate.cost,norm_mul,wave_norm,mul_one]

namespace Quiet

variable (h : Quiet p q X Z D Ψ v)
include h


theorem pos : 0 < D := zero_lt_one.trans_le (h.size.trans h.top)

theorem xpos : 0 < X := (pow_pos h.pos 10).trans_le h.dim

theorem room (hk : (k:ℝ) ≤ Z) : 2*(k*q) ≤ p := by
  have hh : (k:ℝ)*q ≤ D*(4*D) :=
    mul_le_mul (hk.trans h.top) (h.upper.trans (by linarith [h.top])) (by positivity) h.pos.le
  have hl := (pow_le_pow_right₀ (h.size.trans h.top) (by decide : 2 ≤ 10)).trans h.dim
  exact_mod_cast (show 2*((k:ℝ)*q) ≤ p by linarith [h.lo,sq_nonneg D])

theorem arch_early (t : ℝ) : early (archTerm p X Ψ t) := by
  intro x hx
  have ht := ((h.regular t).support x hx).2
  exact_mod_cast (show 2*(x.val:ℝ) < p by linarith [h.lo,h.xpos])

theorem error (hk : (k:ℝ) ≤ Z) (ht : |t| ≤ 100*Z) :
    (k:ℝ)*q*(D*((1+|t|)/X))*D ≤ D^6/X := by
  have hd := h.pos
  have hx := h.xpos
  have hh : (k:ℝ)*q ≤ D*(4*D) :=
    mul_le_mul (hk.trans h.top) (h.upper.trans (by linarith [h.top])) (by positivity) hd.le
  have he : (1+|t|)/X ≤ 101*D/X := div_le_div_of_nonneg_right
    (by linarith [h.size,h.top]) hx.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hh (mul_le_mul_of_nonneg_left he hd.le)
    (by positivity) (by positivity)) hd.le).trans ?_
  refine le_trans (le_of_eq (by ring : _ = 404*(D^5/X))) ?_
  exact (mul_le_mul_of_nonneg_right (show 404 ≤ D by linarith [h.large])
    (by positivity)).trans_eq (by ring)

end Quiet

end
end
end Collisions.ModelBound
