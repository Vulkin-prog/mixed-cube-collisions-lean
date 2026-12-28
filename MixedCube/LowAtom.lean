module

public import MixedCube.AdditiveNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Real and arithmetic frequencies on the product cutoff -/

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

variable [NeZero p]

theorem period_cost [NeZero q] (V : ZMod q → ℂ) (F : ZMod p → ℂ)
    (hh : ∀ ν : ZMod q, Separate.cost (shifted ν F) ≤ C) :
    Separate.cost (fun x : ZMod p => V x.val * F x) ≤ Separate.cost V * C := by
  have he (x : ZMod p) : V x.val * F x =
      ∑ ν, ft V ν * shifted ν F x := by
    conv_lhs => rw [← Spectrum.inversion V x.val]
    simp only [sum_mul,mul_assoc,shifted]
  simp_rw [he]
  refine (cost_sum univ (fun ν x => ft V ν * shifted ν F x)).trans ?_
  rw [Separate.cost,sum_mul]
  exact sum_le_sum fun ν _ => (cost_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hh ν) (norm_nonneg _))

theorem low_atom (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hS : Sample X D ((1+|t|)/X) 1 (archTerm p X Ψ t))
    (hr : 0 < r) (hd : 0 < d) (hf : f ∈ group d) (ht : t ∈ keep Z r d) :
    Separate.cost (atom p X Ψ (r,f) t) ≤ D^2 * (√Z/√(r:ℝ)) := by
  have hm := mem_group.mp hf
  subst d
  let _ : NeZero (levelOf (r,f)) := ⟨(Nat.mul_pos hr hd).ne'⟩
  have hD := hC.pos
  have hs := period_cost (gaussWave (lifted (r,f))) _ (shifted_cost
    (by linarith [hC.large] : 0 < X) h.hi (le_add_of_nonneg_right (abs_nonneg t)) hS)
  unfold Mass.atom
  simp_rw [profile_wave]
  refine hs.trans ((mul_le_mul_of_nonneg_right (gaussWave_cost _) (by positivity)).trans ?_)
  rw [show (levelOf (r,f):ℝ) = r*(f.modulus:ℝ) from Nat.cast_mul _ _]
  have hw : √((r:ℝ)*f.modulus) * √(1+|t|) ≤ √Z/√(r:ℝ) := by
    rw [le_div_iff₀ (by positivity),← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (le_trans (le_of_eq (by ring)) (show (r:ℝ)^2*f.modulus*(1+|t|) ≤ Z from ht))
  rw [mul_left_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (show 40000 ≤ D by linarith [hC.big])
    hD.le).trans_eq (sq D).symm) hw (by positivity) (sq_nonneg _)

end
end
end Collisions.Mass
