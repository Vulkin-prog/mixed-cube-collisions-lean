module

public import MixedCube.ChosenModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Energy bounds requiring only the fourth moment of the input -/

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


def Fourth (F : ZMod p → ℂ) (B : ℝ) := (𝔼 x, ‖F x‖^4) ≤ B^4

theorem fourth_shift (hF : Fourth F B) (h : ZMod p) :
    (𝔼 x, ‖F (x+h)‖^4) ≤ B^4 := by
  refine le_trans (le_of_eq ?_) hF
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact congrArg (· / (Fintype.card (ZMod p):ℝ))
    (Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ => rfl)

theorem fourth_pair (hG : Fourth G A) (hF : Fourth F B) (h : ZMod p) :
    (𝔼 x, ‖crossDerivative G F h x‖^2) ≤ A^2*B^2 := by
  simp only [crossDerivative,norm_mul,norm_star,mul_pow]
  apply le_of_sq_le_sq _ (by positivity)
  have he := expect_mul_sq_le_sq_mul_sq univ (fun x => ‖G x‖^2)
    (fun x => ‖F (x+h)‖^2)
  simp only [← pow_mul,mul_pow,show 2*2 = (4:ℕ) by decide] at he ⊢
  exact he.trans (mul_le_mul hG (fourth_shift hF h) (by positivity) (by positivity))

theorem fourth_mode (hG : Fourth G A) (hF : Fourth F 1) (h : ZMod p) :
    ∑ ξ, ‖ft (crossDerivative G F h) ξ‖^2 ≤ A^2 := by
  rw [parseval]
  simpa only [one_pow,mul_one] using fourth_pair hG hF h

theorem fourth_sum (hF : Fourth F 1) (h : ZMod p) :
    ∑ y, ‖multiplicativeDerivative F h y‖^2 ≤ (p:ℝ) := by
  have he := fourth_pair hF hF h
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,one_pow,mul_one,div_le_iff₀
    (by have := NeZero.pos p;positivity),one_mul] at he
  exact he

theorem convolution_fourth (hm : 0 < M) (hn : 0 < N) (hx : 4*(M*N) < p)
    (hb : Budget (M*N) T) (hp : (p:ℝ) ≤ (M*N)^20)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hc : ∀ j ∈ dyad N, ‖b j‖ ≤ 1) :
    Fourth (convolution p M N a b) T := by
  unfold Fourth
  refine le_trans (expect_le_expect (g := fun _ => T^4) ?_) (Fintype.expect_const _).le
  intro x _
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
  have hh := Model.convolution_le hm hn hx zero_le_one ha hc x
  rw [one_pow,mul_one] at hh
  exact hh.trans (hb.tau x.val ((Nat.cast_le.mpr (ZMod.val_lt x).le).trans hp))

end
end
end Collisions.Cube
