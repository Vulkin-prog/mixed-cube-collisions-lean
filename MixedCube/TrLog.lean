module

public import MixedCube.TrLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Partial summation on the logarithmic factor before rectangular subdivision -/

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

def after (r : ℕ) : Fn := ⟨fun n => if r < n then 1 else 0,by simp⟩
def increment (r : ℕ) := Real.log ((r+1:ℕ):ℝ) - Real.log r

theorem after_apply (r n : ℕ) : after r n = if r < n then 1 else 0 := rfl
theorem after_plain (X : ℝ) (r : ℕ) : Plain X (after r) :=
  ⟨fun n => by rw [after_apply];split <;> norm_num,Or.inr ⟨r,fun n _ => rfl⟩⟩
theorem ones_plain (X : ℝ) : Plain X ones := by
  have he : ones = after 0 := by
    ext n
    by_cases h : n = 0
    · simp [h]
    have hn := Nat.pos_of_ne_zero h
    rw [after_apply,ite_eq_left hn,ones_at hn]
  rw [he];exact after_plain ..

theorem increment_nn (r : ℕ) : 0 ≤ increment r := by
  cases r with
  | zero => simp [increment]
  | succ k => exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr <| Nat.le_succ _))

theorem telescope (n : ℕ) : ∑ r ∈ range n, increment r = Real.log n := by
  simpa only [increment,Nat.cast_zero,Real.log_zero,sub_zero] using
    sum_range_sub (fun k : ℕ => Real.log k) n

theorem increments (hx : Ambient X ε) :
    ∑ r ∈ range ⌊X⌋₊, |increment r| ≤ X^ε := by
  simp only [abs_of_nonneg (increment_nn _),telescope]
  have hp := hx.xp
  have hl := Nat.floor_pos.mpr hx.one
  exact (Real.log_le_log (by positivity) ((Nat.floor_le hp.le).trans (by linarith : X ≤ 2*X))).trans
    (by linarith [hx.logs.l])

theorem logarithm (hx : 0 ≤ X) (n : ℕ) (hn : (n:ℝ) ≤ X) :
    logWeight n = ∑ r ∈ range ⌊X⌋₊, increment r * after r n := by
  rw [ArithmeticFunction.log_apply,← telescope]
  simp only [after_apply,mul_ite_zero,mul_one,← sum_filter]
  have he : (range ⌊X⌋₊).filter (· < n) = range n := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le ((Nat.le_floor_iff hx).mpr hn))
  rw [he]

end
end
end Collisions.Transfer
