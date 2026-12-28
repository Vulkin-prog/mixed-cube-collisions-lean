module

public import MixedCube.VolumeMotion
public import FreeNumerator.Circular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A closed half-period geometric bound -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}


theorem chord (hf : |f| ≤ 1/2) : 4*|f| ≤ ‖additive f - 1‖ := by
  have hh : 4*|f - round f| ≤ ‖additive f - 1‖ := FreeNumerator.chord f
  obtain ⟨hl,hu⟩ := abs_le.mp hf
  rcases hu.eq_or_lt with h|h
  · have he : round f = 1 := round_eq_iff.mpr (by rw [h];norm_num)
    rw [he,Int.cast_one,show f-1 = -f by linarith,abs_neg] at hh
    exact hh
  have he : round f = 0 := round_eq_zero_iff.mpr ⟨hl,h⟩
  simpa only [he,Int.cast_zero,sub_zero] using hh

theorem interval_chord (hf : |f| ≤ 1/2) {V : ℤ → ℂ}
    (hu : ∀ i, ‖V i‖ = 1) (hs : ∀ i, V (i+1) = V i * additive f) (s : Finset ℤ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℤ, i ≤ k → k ≤ j → k ∈ s) :
    ‖∑ i ∈ s, V i‖ * |f| ≤ 1/2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have he : s = Icc (s.min' h) (s.max' h) := by
    ext x;rw [mem_Icc]
    exact ⟨fun hx => ⟨min'_le _ _ hx,le_max' _ _ hx⟩,fun hx =>
      hc _ (min'_mem _ _) _ (max'_mem _ _) x hx.1 hx.2⟩
  have hh := ladder (s.min' h) (s.max' h) V (additive f) hu hs
  rw [← he] at hh
  linarith [(mul_le_mul_of_nonneg_left (chord hf) (norm_nonneg (∑ i ∈ s, V i))).trans hh]

theorem check_between {a b : ℤ} (ha : check G D₀ t x a) (hb : check G D₀ t x b)
    (hl : a ≤ u) (hu : u ≤ b) : check G D₀ t x u := by
  refine ⟨ha.1,fun v hv => ?_⟩
  let c := (v.right.1:ℝ)+v.right.2*((x.2:ℝ)/x.1)
  have he (r : ℤ) : v.gap D₀ x r = v.gap D₀ x 0+c*r := by
    unfold c Gate.gap ordinate;push_cast;ring
  rcases le_total c 0 with h|h
  · refine lt_of_le_of_lt ?_ (ha.2 _ hv)
    rw [he u,he a]
    exact add_le_add_right (mul_le_mul_of_nonpos_left (Int.cast_le.mpr hl) h) _
  refine lt_of_le_of_lt ?_ (hb.2 _ hv)
  rw [he u,he b]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hu) h) _

end
end
end Collisions.Determinant
