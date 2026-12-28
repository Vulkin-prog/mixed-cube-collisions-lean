module

public import MixedCube.ShortAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting in a single residue class and deleting the origin -/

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


theorem step_bound (hd : d ∣ m) (hm : m ≠ 0) : |(d:ℝ)| ≤ |(m:ℝ)| := by
  simpa using
    (Nat.cast_le (α := ℝ)).mpr (Int.natAbs_le_of_dvd_ne_zero hd hm)

theorem ways_progression (f : ι → ℤ) (hh : 0 < H) (hd : d ≠ 0)
    (hf : ∀ i ∈ s₀, f i ∈ dyad H)
    (he : ∀ i ∈ s₀, ∀ j ∈ s₀, d ∣ f i - f j) :
    Ways s₀ f (1+H/|(d:ℝ)|) := by
  apply packing (fun t : ℤ => (t:ℝ)) (by positivity) hh.le
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    linarith [(mem_dyad.mp (hf i hi)).2,(mem_dyad.mp (hf j hj)).1]
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [← Int.cast_sub]
  exact step_bound (he i hi j hj) (sub_ne_zero.mpr hab)

theorem ways_multiples (f : ι → ℤ) (hh : 0 ≤ H) (hd : d ≠ 0)
    (hf : ∀ i ∈ s₀, |(f i:ℝ)| ≤ H) (hn : ∀ i ∈ s₀, f i ≠ 0)
    (he : ∀ i ∈ s₀, d ∣ f i) :
    Ways s₀ f (3*(H/|(d:ℝ)|)) := by
  by_cases hs : s₀.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have hu : 1 ≤ H/|(d:ℝ)| := (one_le_div (by positivity)).mpr
      ((step_bound (he i hi) (hn i hi)).trans (hf i hi))
    have ht := ways_abs (S := s₀) (fun j => f j/d) hu (fun j hj => by
      rw [le_div_iff₀ (by positivity),← abs_mul,← Int.cast_mul,Int.ediv_mul_cancel (he j hj)]
      exact hf j hj)
    refine le_trans ?_ ht
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun a => a/d) ?_ ?_)
    · rintro _ h;obtain ⟨j,hj,rfl⟩ := mem_image.mp h;exact mem_image_of_mem _ hj
    intro a ha b hb hab
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    exact (Int.ediv_mul_cancel (he j hj)).symm.trans
      ((congrArg (· * d) hab).trans (Int.ediv_mul_cancel (he k hk)))
  simp only [not_nonempty_iff_eq_empty.mp hs,Ways,image_empty,card_empty,Nat.cast_zero]
  positivity

theorem ways_offset (f : ι → ℤ) (t : ℤ) (hh : 0 ≤ H) (hd : d ≠ 0)
    (hf : ∀ i ∈ s₀, |(f i:ℝ)-t| ≤ H) (hn : ∀ i ∈ s₀, f i ≠ t)
    (he : ∀ i ∈ s₀, d ∣ f i-t) :
    Ways s₀ f (3*(H/|(d:ℝ)|)) := by
  have ht := ways_multiples (s₀ := s₀) (fun i => f i-t) hh hd
    (fun i hi => by rw [Int.cast_sub];exact hf i hi)
    (fun _ hi => sub_ne_zero.mpr (hn _ hi)) he
  refine le_trans ?_ ht
  exact Nat.cast_le.mpr (card_le_card_of_injOn (fun a => a-t)
    (by rintro _ h;obtain ⟨i,hi,rfl⟩ := mem_image.mp h;exact mem_image_of_mem _ hi)
    (by intro i _ j _ he;exact sub_left_inj.mp he))

theorem ways_arguments (f : ι → ℤ) (hq : q ∈ dyad w.Q) (hu : IsCoprime q n)
    (hf : ∀ i ∈ s₀, f i ∈ dyad w.M)
    (hd : ∀ i ∈ s₀, q ∣ f i*n-w.a) :
    Ways s₀ f (2*w.U) := by
  have ht := pos_dyad hq
  refine (ways_progression f w.mp ht.ne' hf ?_).mono ?_
  · intro i hi j hj
    apply hu.dvd_of_dvd_mul_right
    rw [sub_mul,← sub_sub_sub_cancel_right _ _ w.a]
    exact dvd_sub (hd i hi) (hd j hj)
  have he := (mem_dyad.mp hq).1
  rw [abs_of_pos (w.qp.trans he)]
  have hw := (div_le_iff₀ (w.qp.trans he)).mpr (w.mul_ratio.trans
    (mul_le_mul_of_nonneg_left he.le w.up.le))
  linarith [w.uone]

end
end
end Collisions.Bilinear
