module

public import MixedCube.ShiftProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pointwise estimate on each induced profile -/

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

def commonMass (r z : ℕ) :=
  ∑ l ∈ r.divisors, if l ∣ z then (l:ℝ)/r else 0

theorem common_nn (r z : ℕ) : 0 ≤ commonMass r z :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem trace_bound (s : Band) (z : ℕ) :
    ‖score s z‖ ≤ commonMass s.1 z * s.1 := by
  let ψ := s.2.character
  rw [score,divisorTrace,commonMass,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun l hl => ?_)
  split
  next h =>
    have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_refl s.1)
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hl).2)
    rw [div_mul_cancel₀ _ (by positivity),norm_mul,Model.amplitude,norm_mul,norm_mul,
      Complex.norm_natCast]
    have hm : ‖(ArithmeticFunction.moebius (s.1/l):ℂ)‖ ≤ 1 := Bilinear.mu_le _
    exact (mul_le_of_le_one_right (by positivity) (ψ.norm_le_one _)).trans
      ((mul_le_of_le_one_right (by positivity) ((ψ⁻¹).norm_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) hm))
  simp

theorem atom_point (hr : 0 < s.1) (hs : Sample X D ((1+|t|)/X) 1 (archTerm p X Ψ t))
    (x : ZMod p) :
    ‖atom p X Ψ s t x‖ ≤ D * commonMass s.1 x.val * √(s.1:ℝ) := by
  rw [atom,profile_eq hr,norm_mul,norm_mul,gauss_norm hr]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (trace_bound _ _) (by positivity))
    (hs.simple x) (norm_nonneg _) (by have := common_nn s.1 x.val;positivity)).trans_eq ?_
  have h : (0:ℝ) < s.1 := by positivity
  have he := Real.sq_sqrt h.le
  field_simp
  ring_nf
  rw [he]
  ring

theorem point_mixture [NeZero p] (x : ZMod p) (hK : 0 ≤ K)
    (h : Mixture {H | ‖H x‖ ≤ K} A F) : ‖F x‖ ≤ A*K := by
  let a (y : ZMod p) := if y = x then (p:ℂ) else 0
  have he (f : ZMod p → ℂ) : Peaks.test a f = f x := by
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [Peaks.test,Fintype.expect_eq_sum_div_card,ZMod.card]
    simp [a,mul_ite,hp]
  rw [← he F]
  exact h a K hK fun f hv => by rw [he];exact hv

end
end
end Collisions.Mass
