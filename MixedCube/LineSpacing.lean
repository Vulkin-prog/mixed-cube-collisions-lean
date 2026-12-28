module

public import MixedCube.ColumnRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Integral points on a line and summation over their common divisor -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


theorem gcd_pos (hm : 0 < m) (n : ℤ) : 0 < m.gcd n := by
  by_contra! h
  have hh := Int.gcd_dvd_left m n
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_dvd_iff] at hh
  exact hm.ne' hh

theorem line_spacing (f : ι → ℤ) (hm : 0 < m) (hl : 1 ≤ L)
    (hu : ∀ i ∈ s₀, ∀ j ∈ s₀, (f i:ℝ)-f j ≤ L*m)
    (he : ∀ i ∈ s₀, ∀ j ∈ s₀, m ∣ n*(f i - f j))
    (hf : Set.InjOn f (↑s₀)) :
    (s₀.card:ℝ) ≤ 2*L*(m.gcd n:ℝ) := by
  have hg := gcd_pos hm n
  have hg' : 1 ≤ (m.gcd n:ℝ) := by exact_mod_cast hg
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  refine le_trans ?_ (show 1+L*m/((m:ℝ)/m.gcd n) ≤ 2*L*(m.gcd n:ℝ) by
    rw [div_div_eq_mul_div, mul_right_comm L, mul_div_cancel_right₀ _ hp.ne']
    linarith [one_le_mul_of_one_le_of_one_le hl hg'])
  refine packing (fun i => (f i:ℝ)) (by positivity) (mul_nonneg (by linarith) hp.le) hu ?_
  intro i hi j hj hn
  have hd := gcd_factor (he i hi j hj)
  have he' := step_bound hd (mul_ne_zero (by positivity : (m.gcd n:ℤ) ≠ 0)
    (sub_ne_zero.mpr (fun he => hn (hf hi hj he))))
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,abs_mul,abs_of_pos hp,
    abs_of_nonneg (Nat.cast_nonneg _),mul_comm] at he'
  exact (div_le_iff₀ (by positivity)).mpr he'

theorem variable_gcd (w : Stage) (f : ι → ℤ) (hm : 0 < m)
    (ht : |(m:ℝ)| ≤ w.Y^20) (hh : 0 ≤ H) (hl : 0 ≤ L)
    (hf : ∀ i ∈ s₀, 0 < f i ∧ (f i:ℝ) ≤ H)
    (h : ∀ i ∈ s₀, ∀ I ⊆ s₀, (∀ j ∈ I, f j = f i) →
      (I.card:ℝ) ≤ L*(m.gcd (f i):ℝ)) :
    (s₀.card:ℝ) ≤ 2*w.x*(3*H*L) := by
  refine by_fibres (signed_ways w.budget (fun i => (m.gcd (f i):ℤ)) hm.ne' ht
    (fun _ _ => Int.gcd_dvd_left ..)) (by positivity) ?_
  intro i hi I hI he
  have hp := gcd_pos hm (f i)
  have hz : (m.gcd (f i):ℤ) ≠ 0 := by positivity
  have hd (j) (hj : j ∈ I) : (m.gcd (f i):ℤ) ∣ f j := by
    rw [← he j hj];exact Int.gcd_dvd_right ..
  have ha (j) (hj : j ∈ I) : |(f j:ℝ)| ≤ H := by
    rw [abs_of_pos (by exact_mod_cast (hf j (hI hj)).1 : 0 < (f j:ℝ))]
    exact (hf j (hI hj)).2
  have hw := ways_multiples f hh hz ha (fun j hj => (hf _ (hI hj)).1.ne') hd
  refine (by_fibres hw (by positivity : 0 ≤ L*(m.gcd (f i):ℝ)) ?_).trans_eq ?_
  · intro j hj S hS hs
    rw [← Int.natCast_inj.mp (he j hj)]
    exact h _ (hI hj) _ (hS.trans hI) hs
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  field_simp

end
end
end Collisions.Bilinear
