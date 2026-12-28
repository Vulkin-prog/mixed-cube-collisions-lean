module

public import MixedCube.SwLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two signs and the zero term in a triangular frequency weight -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}

def triangle (n : ℕ) (f : ℤ → ℂ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, f ((i:ℤ)-j)

theorem one_half (n : ℕ) (f : ℤ → ℂ) :
    ∑ i ∈ range n, f ((n:ℤ)-i) = ∑ i ∈ Icc 1 n, f i := by
  refine sum_bij' (fun i _ => n-i) (fun j _ => n-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi;rw [mem_Icc];rw [mem_range] at hi;omega
  · intro i hi;rw [mem_range];rw [mem_Icc] at hi;omega
  · intro i hi;rw [mem_range] at hi;omega
  · intro i hi;rw [mem_Icc] at hi;omega
  intro i hi;rw [mem_range] at hi;rw [Nat.cast_sub hi.le]

theorem triangle_eq (n : ℕ) (f : ℤ → ℂ) :
    triangle n f = ∑ k ∈ range n,
      (f 0+(∑ i ∈ Icc 1 k, f i)+(∑ i ∈ Icc 1 k, f (-(i:ℤ)))) := by
  unfold triangle
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun k =>
      (f 0+(∑ i ∈ Icc 1 k, f i)+(∑ i ∈ Icc 1 k, f (-(i:ℤ)))))]
    have he : ∑ i ∈ range n, f ((i:ℤ)-n) = ∑ i ∈ Icc 1 n, f (-(i:ℤ)) := by
      simpa only [neg_sub] using one_half n (fun i => f (-i))
    simp_rw [sum_range_succ (n:=n)]
    rw [sum_add_distrib,ih,one_half,he,sub_self];ring

theorem triangle_norm (f : ℤ → ℂ) (h₀ : ‖f 0‖ ≤ A)
    (h₁ : ∀ i < n, ‖∑ j ∈ Icc 1 i, f j‖ ≤ B)
    (h₂ : ∀ i < n, ‖∑ j ∈ Icc 1 i, f (-(j:ℤ))‖ ≤ B) :
    ‖triangle n f‖ ≤ n*(A+B+B) := by
  rw [triangle_eq]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => A+B+B) ?_).trans_eq (by simp;ring))
  intro i hi
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h₀ (h₁ i (mem_range.mp hi)))) (h₂ i (mem_range.mp hi)))

theorem init_row (hn : (n:ℝ) ≤ H) (hi : i < n) :
    Row H (Icc 1 i) := by
  refine ⟨fun _ h => (mem_Icc.mp h).1,fun j hj => ?_,fun _ h _ k _ e f => ?_⟩
  · exact (Nat.cast_le.mpr ((mem_Icc.mp hj).2.trans hi.le)).trans hn
  exact mem_Icc.mpr ⟨(mem_Icc.mp h).1.trans e,f.trans (mem_Icc.mp k).2⟩

end
end
end Collisions.Switch
