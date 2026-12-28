module

public import MixedCube.MinorPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Offset and shift counts on a fixed line -/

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

def Base.offsets (b : Base) := (b.pattern 0).offsets
def Base.shifts (b : Base) := (b.pattern 0).shifts

theorem Base.of_keys (hm : b₁.main = b₂.main) (hr : b₁.ratios = b₂.ratios) (hd : b₁.d = b₂.d)
    (hj : b₁.offsets = b₂.offsets) (hk : b₁.shifts = b₂.shifts) : b₁ = b₂ := by
  simp only [Base.main,Prod.mk.injEq] at hm
  have he := same_pattern (π₁ := b₁.pattern 0) (π₂ := b₂.pattern 0) hr hj hk hm.2.1
    (Prod.ext rfl (Prod.ext hm.2.2.1 hm.2.2.2))
  exact Base.ext hm.1 hd hm.2.1 (congrArg Pattern.left he) (congrArg Pattern.right he)

theorem ways_offsets (hs : Bin K G L R J B₀) (hi : ∀ i ∈ F, Range Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hm : ∀ i ∈ F, i.main = b₁.main)
    (hr : ∀ i ∈ F, i.ratios = b₁.ratios) (hd : ∀ i ∈ F, i.d = b₁.d) :
    Ways F Base.offsets (3*K*b₁.common*(1+J/R)) := by
  let f (b : Base) := b.pattern 0
  have h : ∀ i ∈ F.image f, Boxed K G L R J b₁.d i := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
    rw [← hd i hi']
    exact (hi i hi').boxed
  have he : ∀ i ∈ F.image f, i.ratios = (f b₁).ratios ∧ i.ell = b₁.ell := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
    exact ⟨hr _ hi',congrArg (fun q => q.2.1) (hm _ hi')⟩
  have hc := line_choices hs.toScales h h₁.boxed (fun i hi => (he i hi).1)
    (fun i hi => (he i hi).2)
  rw [Ways,image_image] at hc
  exact hc

theorem ways_shifts (hs : Bin K G L R J B₀) (hi : ∀ i ∈ F, Range Y K G L R J B₀ a i) :
    Ways F Base.shifts (3*(K*J)*(3*(K*J))) := by
  have ht := one_le_mul_of_one_le_of_one_le hs.const hs.step
  have hl := ways_abs (S := F) (fun i => i.shifts.1) ht fun i hm => (hi _ hm).boxed.shift₁
  have hr := ways_abs (S := F) (fun i => i.shifts.2) ht fun i hm => (hi _ hm).boxed.shift₂
  exact hl.pair hr

end
end
end Collisions.Second
