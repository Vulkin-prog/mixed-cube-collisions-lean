module

public import MixedCube.TrMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Power bounds for the mesh width and both ends of a product -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}

theorem binomial (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    (1+t)^k-1 ≤ 2^k*t := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have hh := pow_le_pow_left₀ (by positivity) (show 1+t ≤ 2 by linarith) k
    rw [pow_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_right hh ht]

def steps (X u : ℝ) := ⌊X^(2*u)⌋₊

structure SetUp (X ε η μ ν ω z ρ u : ℝ) (k : ℕ) : Prop extends Ambient X ε, Margins μ ω ρ u ε k where
  many : (2:ℝ)^k ≤ X^ε
  lo : 0 < η
  hi : η < 1/19200
  zpos : 0 < z
  save : Uniform X η μ ν ω z k

namespace SetUp
variable (h₀ : SetUp X ε η μ ν ω z ρ u k)
include h₀
theorem steps_pos : 0 < steps X u :=
  Nat.floor_pos.mpr (Real.one_le_rpow h₀.one (by linarith [h₀.rate]))

theorem steps_low : X^(2*u-ε) ≤ steps X u := by
  have hh : (1:ℝ) ≤ steps X u := by exact_mod_cast h₀.steps_pos
  apply h₀.half
  linarith [show X^(2*u) < (steps X u:ℝ)+1 from Nat.lt_floor_add_one _]

theorem mesh : Mesh X (X^(1-u)) ρ k (steps X u) := by
  have hp := h₀.xp
  have ht : (1:ℝ) ≤ steps X u := by exact_mod_cast h₀.steps_pos
  have hs : Cover X ((2:ℝ)^k) ε := ⟨by positivity,h₀.many⟩
  refine ⟨hp,h₀.steps_pos,by positivity,?_,?_⟩
  · exact ((hs.mul (h₀.pow _) hp).weaken h₀.one (by linarith [h₀.edge,h₀.tiny,h₀.pos])).le
  have hu := binomial (by positivity) (one_div_le_one_div_of_le zero_lt_one ht |>.trans
    (by norm_num : (1:ℝ)/1 ≤ 1)) k
  exact (mul_le_mul_of_nonneg_right hu hp.le).trans (((hs.mul
    (h₀.c1.div h₀.steps_low hp) hp).mul h₀.unit hp).weaken h₀.one (by linarith [h₀.tiny,h₀.pos])).le

end SetUp

end
end
end Collisions.Transfer
