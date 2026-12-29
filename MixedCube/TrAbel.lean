module

public import MixedCube.TrTheta
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform summation by parts down to the first prime -/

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
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)

open PrimeVariance.Mixed (Samples)

def invLog (n : ℕ) := (Real.log (max 2 (n:ℝ)))⁻¹

theorem invLog_pos (n : ℕ) : 0 < invLog n :=
  inv_pos.mpr (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left ..)))

theorem invLog_anti : Antitone invLog := by
  intro i j hij
  have ht : 1 < max 2 (i:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  apply inv_anti₀ (Real.log_pos ht)
  exact Real.log_le_log (by linarith) (max_le_max le_rfl (Nat.cast_le.mpr hij))

theorem invLog_le (n : ℕ) : invLog n ≤ 2 := by
  refine (invLog_anti (Nat.zero_le n)).trans ?_
  rw [invLog,Nat.cast_zero,max_eq_left (by norm_num),inv_le_iff_one_le_mul₀
    (by linarith [Real.log_two_gt_d9])]
  linarith [Real.log_two_gt_d9]

theorem invLog_samples (p : ℕ) : Samples 0 p (fun n => (invLog n:ℂ)) 2 := by
  refine ⟨by norm_num,fun i _ => ?_,?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg (invLog_pos i).le]
    exact invLog_le i
  rcases Nat.eq_zero_or_pos p with h|h
  · simp [h]
  have hw (i : ℕ) : ‖(invLog (i+1):ℂ) - invLog i‖ = -invLog (i+1) - -invLog i := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (invLog_anti (Nat.le_succ i))),neg_sub_neg]
  simp only [hw]
  rw [sum_Ico_sub (fun k => -invLog k) h]
  linarith [invLog_pos p, invLog_le 1]

theorem invLog_prime (hn : n.Prime) : Real.log n * invLog n = 1 := by
  rw [invLog,max_eq_right (by exact_mod_cast hn.two_le)]
  exact mul_inv_cancel₀ (Real.log_pos (by exact_mod_cast hn.one_lt : (1:ℝ) < n)).ne'

end
end
end Collisions.Transfer
