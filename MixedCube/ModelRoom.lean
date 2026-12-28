module

public import MixedCube.MixedBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The common interval for the two model bounds -/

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

structure Room (p : ℕ) (X U V γ : ℝ) : Prop where
  size : 1 ≤ X
  pos : 0 < γ
  left : X^γ ≤ U
  order : U ≤ V
  prod : U*V = X
  lo : 4000*X ≤ p
  hi : (p:ℝ) ≤ 8000*X

def Inputs (U V : ℝ) (a b : ℤ → ℂ) :=
  (∀ i ∈ dyad U, ‖a i‖ ≤ 1) ∧ (∀ j ∈ dyad V, ‖b j‖ ≤ 1)

theorem star_pos (hg : 0 < γ) : 0 < sigmaStar γ := lt_min (by positivity) (by norm_num)

theorem star_room (γ : ℝ) (hg : 0 < γ) : 6*sigmaStar γ ≤ Arc.beta γ := by
  unfold sigmaStar Arc.beta
  refine le_min ?_ ?_ <;> linarith [min_le_left (γ/8) (1/40:ℝ),min_le_right (γ/8) (1/40:ℝ)]

namespace Room

variable (h : Room p X U V γ)
include h
omit [NeZero p]


theorem ranges (ha : Inputs U V a b) : Arc.Ranges p X (X^Arc.beta γ) U V a b := by
  obtain ⟨hl,hh,hu⟩ := Arc.aux_range h.size h.pos h.left
  exact ⟨hl,hh,hu,h.order,h.prod,h.lo,h.hi,ha.1,ha.2⟩

theorem upper : X^Arc.beta γ ≤ U := (Arc.aux_range h.size h.pos h.left).2.2

theorem small_cut (hz : 1 ≤ Z) (he : Z ≤ X^sigmaStar γ) :
    Z^2 ≤ X^Arc.beta γ ∧ Z^3 ≤ U ∧ Z^6 ≤ U := by
  have hh : Z^6 ≤ X^Arc.beta γ := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hz) he 6).trans ?_
    rw [← Real.rpow_mul_natCast (zero_le_one.trans h.size)]
    exact Real.rpow_le_rpow_of_exponent_le h.size (by norm_num;linarith [star_room γ h.pos])
  exact ⟨(pow_le_pow_right₀ hz (by decide : 2 ≤ 6)).trans hh,
    (pow_le_pow_right₀ hz (by decide : 3 ≤ 6)).trans (hh.trans h.upper),hh.trans h.upper⟩

theorem root_pos : 0 < X := zero_lt_one.trans_le h.size

theorem first : 1 ≤ U := (Real.one_le_rpow h.size h.pos.le).trans h.left

end Room

end
end
end Collisions.ModelBound
