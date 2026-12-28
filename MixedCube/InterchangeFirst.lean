module

public import MixedCube.InterchangeBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Opening the inner square and changing the base point -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


theorem row_identity (F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (N : ℝ) (b : ℤ → ℂ) (m k n : ℤ) (h : ZMod p) :
    (if h ∈ H then if n+k ∈ dyad N then
        raw F ξ b m h (n+k)*star (raw F ξ b m h n) else 0 else 0) =
    multiplicativeDerivative F ((m:ZMod p)*k) (h+(m:ZMod p)*n) *
      reply N H ξ b m k (h+(m:ZMod p)*n) n := by
  simp only [raw,reply,link,gate,add_sub_cancel_right,multiplicativeDerivative,Int.cast_add,
    mul_add,wave_shift,star_mul,star_star,← add_assoc]
  split_ifs <;> try simp only [mul_zero,zero_mul]
  have hh := wave_diag (ξ h) ((m:ZMod p)*n)
  apply Eq.trans _ (one_mul _)
  rw [← hh]
  ring

theorem raw_square (F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (N : ℝ) (b : ℤ → ℂ) (m : ℤ) :
    ((∑ h ∈ H, ‖∑ n ∈ dyad N, raw F ξ b m h n‖^2:ℝ):ℂ) =
      ∑ k ∈ Plane.axis N, ∑ y,
        multiplicativeDerivative F ((m:ZMod p)*k) y * response N H ξ b m k y := by
  simp only [Complex.ofReal_sum,dyad_square]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [response,mul_sum]
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_congr rfl fun n _ => ?_
  let d := (m:ZMod p)*n
  have he : H = univ.filter (· ∈ H) := by ext; simp
  conv_lhs => lhs; rw [he]
  rw [sum_filter]
  exact Fintype.sum_equiv (Equiv.addRight d) _ _ fun h => row_identity F H ξ N b m k n h

end
end
end Collisions.Cube
