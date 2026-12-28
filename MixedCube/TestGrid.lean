module

public import MixedCube.GridCost
public import MixedCube.ChargeAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cost of ratios satisfying the first congruence -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

theorem absorb_one (hs : Scales K G L R J) (hd : |(d:ℝ)| ≤ K*R*J/L)
    (hc : 0 < c) (hh : (h:ℝ) ≤ K*L) :
    (h:ℝ)* |(d:ℝ)| ≤ K^2*(1+J/R)*R^2*c := by
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.positive
  have he := mul_le_mul hh hd (abs_nonneg _) (by positivity)
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  refine he.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hc'))
  field_simp
  nlinarith only [hr,hj]

theorem test_cost (hs : Scales K G L R J) (hd : d ≠ 0) (hh : |(d:ℝ)| ≤ K*R*J/L)
    (hv : Visible X d) (hc : 0 < c)
    (hi : ∀ i ∈ I, Boxed K G L R J d i) (ha : ∀ i ∈ I, Active c d X i)
    (hj : π₁ ∈ I) (he : ∀ i ∈ I, i.common = π₁.common) :
    Ways I Pattern.ratios ((34*K^2*(1+J/R)*R^2*c/|(d:ℝ)|)/π₁.common) := by
  obtain ⟨hk,_,_,hr,hu⟩ := hs.positive
  have hp := (hi _ hj).pos hs
  refine le_trans (grade_count (P := I.image Pattern.ratios) hv hd hc hr hp ?_) ?_
  · intro A hm
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
    exact ⟨(hi _ hi').dyad,he i hi',(ha i hi').1⟩
  have hz : R^2*c ≤ K^2*(1+J/R)*R^2*c := by
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) ?_) (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.const) (le_add_of_nonneg_right (by positivity))
  rw [div_div,mul_comm |(d:ℝ)|,le_div_iff₀ (by positivity),
    mul_assoc 2,add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [absorb_one hs hh hc (hi _ hj).height,hz]

end
end
end Collisions.Column
