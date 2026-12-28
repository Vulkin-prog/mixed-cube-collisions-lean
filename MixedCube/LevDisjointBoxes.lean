module

public import MixedCube.LevCollect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing complex weights on disjoint dyads -/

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

theorem unique_box (hp : P ∈ cover 1 H) (hq : Q ∈ cover 1 H) (hm : i ∈ box P)
    (hn : i ∈ box Q) : P = Q := by
  obtain ⟨hl,hr⟩ := (mem_box (cover_pos hp).le).mp hm
  obtain ⟨hl',hr'⟩ := (mem_box (cover_pos hq).le).mp hn
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
  rcases lt_trichotomy j k with h|rfl|h
  · have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh
    linarith
  · rfl
  · have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh
    linarith

theorem dyadic_eq (hf : ∀ i ∈ S, 0 < f₀ i ∧ (f₀ i:ℝ) ≤ H) (a : ι → ℂ) :
    ∑ i ∈ S, a i = ∑ P ∈ cover 1 H, ∑ i ∈ S with f₀ i ∈ box P, a i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hp,hh⟩ := hf i hi
  obtain ⟨P,hP,hp'⟩ := cover_mem hp (show 1 ≤ (f₀ i:ℝ) by exact_mod_cast hp) hh
  rw [sum_eq_single_of_mem P hP,ite_eq_left hp']
  intro Q hQ he
  exact ite_eq_right (fun h => he (unique_box hQ hP h hp'))

theorem sum_price {s₁ s₂ : ℝ} (hx : 0 < X) (hc : (S.card:ℝ) ≤ X^s₁)
    (ha : ∀ i ∈ S, ‖a₀ i‖ ≤ X^s₂) : ‖∑ i ∈ S, a₀ i‖ ≤ X^(s₁+s₂) := by
  refine (norm_sum_le ..).trans ((sum_le_sum ha).trans ?_)
  rw [sum_const,nsmul_eq_mul,Real.rpow_add hx]
  gcongr

theorem sum_dyads {s₁ s₂ : ℝ} (hx : Ambient X s₁) (hh : 0 ≤ H) (ht : H ≤ X^20)
    (hf : ∀ i ∈ S, 0 < f₀ i ∧ (f₀ i:ℝ) ≤ H)
    (ha : ∀ P, X^(-s₁) ≤ P → P ≤ H →
      ‖∑ i ∈ S with f₀ i ∈ box P, a₀ i‖ ≤ X^s₂) :
    ‖∑ i ∈ S, a₀ i‖ ≤ X^(2*s₁+s₂) := by
  rw [dyadic_eq hf]
  have hc := (scope_of hx).dyads 1 H hh ht
  rw [← Real.rpow_mul_natCast hx.xp.le,mul_comm s₁ ((2:ℕ):ℝ)] at hc
  refine sum_price hx.xp (by simpa using hc) ?_
  intro P hp
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
  refine ha P ?_ hr.le
  rw [Real.rpow_neg hx.xp.le,inv_le_iff_one_le_mul₀ (by have := hx.xp; positivity)]
  rw [mul_comm P]
  exact hl.trans (mul_le_mul_of_nonneg_right hx.two (cover_pos hp).le)

end
end
end Collisions.Levels
