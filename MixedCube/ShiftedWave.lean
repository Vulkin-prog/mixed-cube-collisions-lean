module

public import MixedCube.TwoTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A first difference adapted to a rational frequency -/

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

variable [NeZero p] [NeZero q] {ν : ZMod q} {ω : ZMod p}

def shifted (ν : ZMod q) (F : ZMod p → ℂ) (x : ZMod p) :=
  wave ν x.val * F x

def diffAt (ν : ZMod q) (G : ZMod p → ℂ) (x : ZMod p) :=
  G (x+1) - wave ν 1 * G x

theorem shifted_diff (h : F 0 = 0) (ν : ZMod q) (x : ZMod p) :
    ‖diffAt ν (shifted ν F) x‖ = ‖F (x+1) - F x‖ := by
  have he : x+1 = ((x.val+1:ℕ):ZMod p) := by simp
  have hh : shifted ν F (x+1) = wave ν 1 * wave ν x.val * F (x+1) := by
    by_cases ha : x.val+1 < p
    · rw [he,shifted,ZMod.val_natCast_of_lt ha,Nat.cast_add,Nat.cast_one,wave_shift,mul_comm (wave ν _)]
    have hb : x.val+1 = p := by have := x.val_lt;omega
    rw [he,hb,ZMod.natCast_self,shifted,h,mul_zero,mul_zero]
  rw [diffAt,hh,shifted,← mul_assoc,← mul_sub,norm_mul,norm_mul,wave_norm,wave_norm,one_mul,one_mul]

theorem diff_ft (ν : ZMod q) (G : ZMod p → ℂ) (ω : ZMod p) :
    ft (diffAt ν G) ω = ft G ω * (wave ω 1 - wave ν 1) := by
  have he : ft (diffAt ν G) ω =
      ft (fun x => G (x+1)) ω - ft (fun x => wave ν 1 * G x) ω := by
    simp only [ft,diffAt,sub_mul,expect_sub_distrib]
  rw [he,ft_shift,ft_mul]
  ring

theorem diff_gap (ν : ZMod q) (G : ZMod p → ℂ) (ω : ZMod p) :
    ‖ft G ω‖ * distZ (frac ω - frac ν) ≤ ‖ft (diffAt ν G) ω‖ := by
  rw [diff_ft,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := two_waves ν ω 1
  rw [Nat.cast_one,Nat.cast_one,pow_one] at he
  refine (chord_bound _).trans_eq ?_
  rw [← he,← wave_diag ω 1,← sub_mul,norm_mul,norm_star,wave_norm,mul_one]

end
end
end Collisions.Mass
