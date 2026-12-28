module

public import MixedCube.LayerDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The counting estimates for fourth moments and eight-vertex cubes -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}

variable [Fintype ι]

abbrev Index (R : ℕ) := ↥(Icc 1 R)

def row (x : ι → Index R) (i : ι) := (x i).val

variable {a₁ a₂ : ℕ → ℝ} {C E : ℝ} {b : (ι → Index R) → ℂ}

omit [Fintype ι] in
theorem row_mem (x : ι → Index R) (i : ι) : row x i ∈ Icc 1 R := (x i).property

omit [Fintype ι] in
theorem row_inj : Function.Injective (row (ι := ι) (R := R)) := by
  intro x y he
  exact funext fun i => Subtype.ext (congrFun he i)

theorem repeated_sum (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (hc : Fintype.card ι = 2*m) (hn : ∀ i ∈ Icc 1 R, 0 ≤ a₁ i)
    (ha : ∑ i ∈ Icc 1 R, a₁ i^m ≤ M) :
    (∑ x : ι → Index R, if Repeated m (row x) then ∏ i, a₁ (x i) else 0) ≤
      (D^(2^(2*m)) * M)^2 := by
  let v (_i : ι) (k : ℕ) := if k ∈ Icc 1 R then a₁ k else 0
  have hv : Budget R m v M := by
    constructor
    · intro _ k
      unfold v
      split
      next h => exact hn k h
      exact le_rfl
    · exact fun _ k hk => ite_eq_right (fun h => (not_le.mpr hk) (mem_Icc.mp h).2)
    intro i
    exact le_trans (sum_le_sum fun k hk => by simp only [v,ite_eq_left hk,le_refl]) ha
  have hM := (sum_nonneg (fun i hi => pow_nonneg (hn i hi) m)).trans ha
  rw [← sum_filter]
  let T := univ.filter (fun x : ι → Index R => Repeated m (row x))
  have he : T.image row ⊆ tables R (family ι m) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hx).2.in_tables hr (fun i => (mem_Icc.mp (row_mem x i)).1)
      (fun i => (mem_Icc.mp (row_mem x i)).2)
  calc
    _ = ∑ k ∈ T.image row, ∏ i, v i (k i) := by
      rw [sum_image row_inj.injOn]
      exact sum_congr rfl fun x _ => prod_congr rfl fun i _ =>
        (ite_eq_left (row_mem x i)).symm
    _ ≤ ∑ k ∈ tables R (family ι m), ∏ i, v i (k i) :=
      sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => prod_nonneg fun i _ => hv.nn i _)
    _ ≤ _ := by
      apply le_of_pow_le_pow_left₀ hm.ne' (sq_nonneg _)
      have hh := family_bound hr hm hd hD hM hv
      rw [hc,pow_mul (D^(2^(2*m))*M)] at hh
      exact hh

theorem unrestricted_sum (ι : Type*) [Fintype ι] (R : ℕ) (a₂ : ℕ → ℝ) :
    (∑ x : ι → Index R, ∏ i, a₂ (x i)) = (∑ k ∈ Icc 1 R, a₂ k)^Fintype.card ι := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => Index R) (fun _ k => a₂ k)]
  rw [prod_const,card_univ,sum_coe_sort]

theorem with_error (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (hc : Fintype.card ι = 2*m) (hn : ∀ i ∈ Icc 1 R, 0 ≤ a₁ i)
    (ha : ∑ i ∈ Icc 1 R, a₁ i^m ≤ M) (hC : 0 ≤ C)
    (hb : ∀ x : ι → Index R, ‖b x‖ ≤
      C * (if Repeated m (row x) then ∏ i, a₁ (x i) else 0) + E * ∏ i, a₂ (x i)) :
    ‖∑ x, b x‖ ≤ C * (D^(2^(2*m)) * M)^2 + E*(∑ k ∈ Icc 1 R, a₂ k)^(2*m) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hb x).trans ?_)
  rw [sum_add_distrib,← mul_sum,← mul_sum,unrestricted_sum,hc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (repeated_sum hr hm hd hD hc hn ha) hC) _

end
end
end Collisions.Layers
