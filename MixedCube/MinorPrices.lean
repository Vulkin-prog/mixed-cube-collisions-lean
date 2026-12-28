module

public import MixedCube.LastDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting possible nonzero minors and both ratio coordinates -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

variable {b₁ b₂ b₃ : Base} {F F₁ F₂ F₃ F₄ : Finset Base} {w₁ w₂ : Summand}
    {U₁ U₂ : Finset Summand}

theorem Range.common_pos (hs : Bin K G L R J B₀) (h₁ : Range Y K G L R J B₀ a b₁) :
    0 < b₁.common := h₁.boxed.pos hs.toScales

theorem Range.ratio_height (h₁ : Range Y K G L R J B₀ a b₁) (hs : Bin K G L R J B₀) :
    (b₁.common:ℝ) ≤ 2*R := by
  have hn := h₁.boxed.dyad.first_ne (zero_lt_one.trans_le hs.ratios)
  have he := Int.natAbs_le_of_dvd_ne_zero (Int.gcd_dvd_left b₁.left.r b₁.right.r) hn
  have hh : (b₁.common:ℝ) ≤ |(b₁.left.r:ℝ)| := by
    simpa [Base.common] using Nat.cast_le (α := ℝ) |>.mpr he
  exact hh.trans h₁.boxed.dyad.2.1

theorem Range.minor_height (h₁ : Range Y K G L R J B₀ a b₁) :
    (b₁.common:ℝ) ≤ K*R*J/L := by
  have he := Int.natAbs_le_of_dvd_ne_zero h₁.boxed.common h₁.minor
  change ((b₁.pattern 0).common:ℝ) ≤ _
  exact le_trans (by simpa using Nat.cast_le (α := ℝ) |>.mpr he) h₁.small

theorem ways_minor (hs : Bin K G L R J B₀) (hi : ∀ i ∈ F, Range Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hh : ∀ i ∈ F, i.common = b₁.common) :
    Ways F Base.d (3*(K*R*J/L)/b₁.common) := by
  have hk := ways_step (S := F) Base.d (R := K*R*J/L/2) (h₁.common_pos hs)
    (by linarith only [h₁.minor_height]) fun i hm => by
      rw [← hh i hm]
      exact ⟨by linarith only [(hi i hm).small],(hi i hm).boxed.common⟩
  exact hk.mono (by apply le_of_eq;ring)

theorem ways_ratios (hs : Bin K G L R J B₀) (hi : ∀ i ∈ F, Range Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hh : ∀ i ∈ F, i.common = b₁.common) :
    Ways F Base.ratios (6*R/b₁.common*(6*R/b₁.common)) := by
  have hl := ways_step (S := F) (fun i => i.left.r) (h₁.common_pos hs)
    (h₁.ratio_height hs) fun i hm => by
      rw [← hh i hm]
      exact ⟨(hi _ hm).boxed.dyad.2.1,Int.gcd_dvd_left ..⟩
  have hr := ways_step (S := F) (fun i => i.right.r) (h₁.common_pos hs)
    (h₁.ratio_height hs) fun i hm => by
      rw [← hh i hm]
      exact ⟨(hi _ hm).boxed.dyad.2.2,Int.gcd_dvd_right ..⟩
  exact hl.pair hr

end
end
end Collisions.Second
