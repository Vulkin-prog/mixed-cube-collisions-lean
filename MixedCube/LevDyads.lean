module

public import MixedCube.LevRationalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing a bound over dyadic windows -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}

theorem decompose (hx : Scope X Z) (hp : 0 ≤ H) (hH : H ≤ X^20)
    (hb : ∀ i ∈ S, 0 < f₀ i ∧ (f₀ i:ℝ) ≤ H) (hu : ∀ i ∈ S, 0 ≤ u₀ i)
    (he : 0 ≤ E)
    (h : ∀ V, 0 < V → V < H → (∑ i ∈ S with f₀ i ∈ box V, u₀ i) ≤ E) :
    ∑ i ∈ S, u₀ i ≤ Z*E := by
  let R := cover 0 H
  calc
    _ ≤ ∑ i ∈ S, ∑ V ∈ R, if f₀ i ∈ box V then u₀ i else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨V,hv,hv'⟩ := cover_mem (hb i hi).1 (by positivity : 0 ≤ (f₀ i:ℝ)) (hb i hi).2
      refine (show u₀ i ≤ if f₀ i ∈ box V then u₀ i else 0 by simp [hv']).trans ?_
      exact single_le_sum (f:=fun V => if f₀ i ∈ box V then u₀ i else 0)
        (fun _ _ => ite_nonneg (hu i hi) le_rfl) hv
    _ ≤ ∑ _ ∈ R, E := by
      rw [sum_comm]
      refine sum_le_sum fun V hV => ?_
      rw [← sum_filter]
      exact h V (cover_pos hV) (mem_filter.mp hV).2.2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hx.dyads _ _ hp hH) he

def amplifier (H x : ℝ) :=
  if circ x = 0 then H else min H (circ x)⁻¹

theorem amp_nn (hp : 0 ≤ H) (x : ℝ) : 0 ≤ amplifier H x := by
  have hh : 0 ≤ circ x := abs_nonneg _
  unfold amplifier
  split <;> positivity

theorem amp_le (H x : ℝ) : amplifier H x ≤ H := by
  unfold amplifier
  split
  · exact le_rfl
  exact min_le_left _ _

theorem amp_dist (H x : ℝ) : amplifier H x * circ x ≤ 1 := by
  unfold amplifier
  have hh : 0 ≤ circ x := abs_nonneg _
  split
  next he => simp [he]
  next he =>
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) hh).trans_eq (inv_mul_cancel₀ he)

theorem amp_gap (hq : 0 < q) (hd : 0 < d) (H : ℝ) (a k : ℤ) (i : ℕ) :
    amplifier H (turn q d a k i) * |(gap q d a k i:ℝ)| ≤ q*(d:ℝ) := by
  rw [gap_size hq hd,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (amp_dist ..)

end
end
end Collisions.Levels
