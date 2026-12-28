module

public import MixedCube.FourthBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From the chosen coefficients to a family of short arcs -/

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


theorem row_square (hm : 1 ≤ M) (hn : 1 ≤ N) (hF : Fourth F 1)
    (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (b : ℤ → ℂ) :
    (rowSum M N F H ξ b)^2 ≤ 6*M*N*p*energy M N H ξ b := by
  let I := dyad M ×ˢ (Plane.axis N ×ˢ (univ : Finset (ZMod p)))
  let L (w : ℤ × ℤ × ZMod p) :=
    multiplicativeDerivative F ((w.1:ZMod p)*w.2.1) w.2.2
  let U (w : ℤ × ℤ × ZMod p) := response N H ξ b w.1 w.2.1 w.2.2
  have he := PrimeVariance.cauchy_sum I L U
  simp only [I,L,U,sum_product,← open_rows,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hm' := zero_lt_one.trans_le hm
  have hn' := zero_lt_one.trans_le hn
  refine (sum_le_sum (fun (m : ℤ) _ => sum_le_sum (fun (k : ℤ) _ =>
    fourth_sum hF ((m:ZMod p)*k)))).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact (mul_le_mul (dyad_bound hm) (mul_le_mul_of_nonneg_right (Plane.axis_size hn)
    (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

def arcTotal (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (c : ℤ → ℝ) :=
  ∑ v ∈ Plane.axis N, ((crowded M N H ξ v (c v)).card:ℝ)

theorem rows_to_arcs (hm : 1 ≤ M) (hn : 1 ≤ N) (hp : M*N ≤ p)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ 1)
    (hF : Fourth F 1) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    ∃ c : ℤ → ℝ, selected (convolution p M N a b) F H ξ ^2 ≤ 2880*arcTotal M N H ξ c := by
  obtain ⟨c,hc⟩ := arcs hn hb M H ξ
  have hm' := zero_lt_one.trans_le hm
  have hn' := zero_lt_one.trans_le hn
  have hp' := (mul_pos hm' hn').trans_le hp
  have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
      (by unfold selected;positivity)) (selected_bound hm ha N b F H ξ) 2
  rw [mul_pow,mul_pow,← pow_mul] at hh
  refine ⟨c,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (p:ℝ)^(2*2:ℕ) by positivity)
  have he := (row_square hm hn hF H ξ b).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  refine hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have hz : 0 ≤ arcTotal M N H ξ c := by unfold arcTotal;positivity
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hm' hn').le hp 3)
    (by positivity : 0 ≤ 2880*p*arcTotal M N H ξ c)
  unfold arcTotal at *
  norm_num only [show (2:ℕ)*2 = 4 by decide]
  linarith only [h]

end
end
end Collisions.Cube
