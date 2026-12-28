module

public import MixedCube.LevRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summation by parts with variation measured over the actual row -/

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
    {q r c d v u w p i j k l m n b g e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

theorem row_parts (h : ∀ i ∈ I, m ≤ i ∧ i ≤ n) (f g : ℕ → ℂ) :
    ∑ i ∈ I, f i * g i =
      f m * ∑ i ∈ I, g i + ∑ j ∈ Ico m n, (f (j+1)-f j) * ∑ i ∈ I with j < i, g i := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Ico m n),← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he : (Ico m n).filter (fun j => j < i) = Ico m i := by
    ext j
    simp only [mem_filter,mem_Ico]
    have := h i hi;omega
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,he,← sum_mul,sum_Ico_sub f (h i hi).1]
  ring

theorem Row.abel (hi : Row H I) (hp : 0 ≤ H) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (f : ℕ → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ A)
    (hd : ∀ i ∈ I, i+1 ∈ I → ‖f (i+1)-f i‖ ≤ B*D)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → ((j:ℝ)-i)*D ≤ 1) (x : ℝ) :
    ‖∑ i ∈ I, f i * phase (i*x)‖ ≤ (A+B)*amplifier H x := by
  have hn := amp_nn hp x
  rcases I.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero];positivity
  let m := I.min' h
  let n := I.max' h
  have hm := I.min'_mem h
  have hk := I.max'_mem h
  have he (i) (hi : i ∈ I) : m ≤ i ∧ i ≤ n := ⟨I.min'_le i hi,I.le_max' i hi⟩
  have hmn : m ≤ n := (he n hk).1
  rw [row_parts he,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf m hm) (hi.peak hp x) (norm_nonneg _) ha
  have hh (i : ℕ) (h : i ∈ Ico m n) : i ∈ I ∧ i+1 ∈ I := by
    rw [mem_Ico] at h
    exact ⟨hi.convex _ hm _ hk i h.1 h.2.le,hi.convex _ hm _ hk _ (by omega) h.2⟩
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => B*D*amplifier H x) (fun i h => ?_)).trans ?_)
  · rw [norm_mul]
    have hl := hd i (hh i h).1 (hh i h).2
    exact mul_le_mul hl ((hi.tail i).peak hp x) (norm_nonneg _) ((norm_nonneg _).trans hl)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hmn]
  convert mul_le_mul_of_nonneg_right (hs _ hm _ hk hmn) (mul_nonneg hb hn) using 1 <;> ring

end
end
end Collisions.Levels
