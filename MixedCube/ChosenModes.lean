module

public import MixedCube.InterchangeFirst
public import MixedCube.Interchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cauchy in the shorter variable for a chosen mode on each active row -/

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


def selected (G F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :=
  ∑ h ∈ H, ‖ft (crossDerivative G F h) (ξ h)‖^2

def rowSum (M N : ℝ) (F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (b : ℤ → ℂ) := ∑ m ∈ dyad M, ∑ h ∈ H, ‖∑ n ∈ dyad N, raw F ξ b m h n‖^2

theorem mode_formula (M N : ℝ) (a b : ℤ → ℂ) (F : ZMod p → ℂ) (ξ : ZMod p → ZMod p)
    (h : ZMod p) :
    (p:ℂ)*ft (crossDerivative (convolution p M N a b) F h) (ξ h) =
      ∑ m ∈ dyad M, a m * ∑ n ∈ dyad N, raw F ξ b m h n := by
  have hp := NeZero.pos p
  rw [ft,Fintype.expect_eq_sum_div_card,ZMod.card,mul_div_cancel₀ _ (by positivity)]
  simp only [crossDerivative,mul_assoc]
  rw [conv_test p M N a b (fun x => star (F (x+h))*star (wave (ξ h) x))]
  simp only [raw,mul_sum,add_comm h,mul_assoc]

theorem selected_bound (hm : 1 ≤ M) (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (N : ℝ)
    (b : ℤ → ℂ) (F : ZMod p → ℂ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (p:ℝ)^2*selected (convolution p M N a b) F H ξ ≤ 2*M*rowSum M N F H ξ b := by
  have hw : (∑ i ∈ dyad M, ‖a i‖^2) ≤ 2*M := by
    refine le_trans ?_ (dyad_bound hm)
    simpa using sum_le_sum (s := dyad M) fun i hi => pow_le_pow_left₀
      (norm_nonneg _) (ha i hi) 2
  rw [selected,rowSum,sum_comm (s := dyad M),mul_sum,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_pow,← Complex.norm_natCast,← norm_mul,mode_formula]
  exact (PrimeVariance.cauchy_sum _ _ _).trans
    (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _))

theorem open_rows (M N : ℝ) (b : ℤ → ℂ) (F : ZMod p → ℂ) (H : Finset (ZMod p))
    (ξ : ZMod p → ZMod p) :
    (rowSum M N F H ξ b:ℂ) =
    ∑ m ∈ dyad M, ∑ k ∈ Plane.axis N, ∑ y,
      multiplicativeDerivative F ((m:ZMod p)*k) y * response N H ξ b m k y := by
  rw [rowSum,Complex.ofReal_sum]
  exact sum_congr rfl fun m _ => raw_square F H ξ N b m

end
end
end Collisions.Cube
