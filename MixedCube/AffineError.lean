module

public import MixedCube.Eliminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An affine approximation controlling both the edge and its original slope -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b Δ δ : ℝ} {S : Finset ℤ}
  {t l m : ℤ} {y : ℤ → ℝ}

def shrink (N R T : ℝ) := T^6*R^4/N

namespace Third
variable (h : Third M N R T b Δ δ t l y S)
include h

theorem affine :
    ∃ a c : ℝ, ∀ i ∈ S, cross t l Δ δ y i = a*i+c := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hn := h.scale.np
  have hk : 12 ≤ thirdQuota M R T := by
    rw [thirdQuota,le_div_iff₀ (by positivity)]
    simpa [mul_assoc] using h.scale.mB (by norm_num : (12:ℝ) ≤ 10^24)
      (by decide : 1 < 2048) (by decide : 3 ≤ 4)
  have he : 4096*M*(16*width M R T/N) ≤ thirdQuota M R T := by
    have hu : 65536 ≤ T^2 := by linarith [h.scale.big,le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)]
    unfold width thirdQuota
    field_simp
    linarith [mul_le_mul_of_nonneg_right hu hn.le,h.scale.order]
  have hits (i : ℤ) (hi : i ∈ S) :
      Hits M ((t:ℝ)*δ-l*Δ) (t*(l:ℝ)*(Δ-δ)) (16*width M R T/N) i := by
    have hu := h.loc i hi
    refine ⟨by rw [abs_of_pos (hm.trans hu.1)];exact hu.2,near_iff.mpr ?_⟩
    change |center _| ≤ _
    rw [h.centering hi]
    exact h.width_bound hi
  obtain ⟨a,c,ha⟩ := affine_lift h.scale.m1 hk he h.count hits
  exact ⟨a,c,fun i hi => (h.centering hi).symm.trans (ha i hi)⟩

theorem error : (t:ℝ)/l*(8/N) ≤ shrink N R T/(4*M) := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hn := h.scale.np
  have hl := h.lp
  have he := h.distant
  unfold width at he
  unfold shrink
  field_simp at he ⊢
  linarith [mul_le_mul_of_nonneg_right (show 32 ≤ T by linarith [h.scale.big])
    (show 0 ≤ T^5*R^4*l by positivity)]

theorem approximation :
    ∃ a c : ℝ, ∀ i ∈ S,
      |(a-Δ)*i+(c+t*Δ)| ≤ 16/N ∧
      Near (t*y i-(a*i+c)) (shrink N R T/(4*M)) := by
  obtain ⟨u,v,hh⟩ := h.affine
  have hl := h.lp
  refine ⟨Δ+u/l,-t*Δ+v/l,?_⟩
  intro i hi
  have he : (Δ+u/l-Δ)*i+(-t*Δ+v/l+t*Δ) = cross t l Δ δ y i/l := by rw [hh i hi];ring
  refine ⟨?_,?_⟩
  · rw [he,abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm]
    exact h.bound hi
  · have hu : |(t:ℝ)/l*err l δ y i| ≤ shrink N R T/(4*M) := by
      rw [abs_mul,abs_of_pos (div_pos h.tp hl)]
      exact (mul_le_mul_of_nonneg_left (center_le (h.other i hi))
        (div_pos h.tp hl).le).trans h.error
    refine ((err_congr t Δ y i).add (Near.abs hu)).change ?_ (by simp)
    have hf := hh i hi
    unfold cross at hf
    field_simp
    linarith

end Third

end
end
end Collisions.Graph
