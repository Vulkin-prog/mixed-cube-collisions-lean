module

public import MixedCube.ClosedChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The full 1/h gain with no derivative estimate -/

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


theorem kernel_empty (hx : ¬ F.Short x) (f : ℝ) (s : ℤ) : kernel F x f s = 0 := by
  have he (u : ℤ) : F.score x u = 0 :=
    by_contra (fun he => hx (F.score_support he).1)
  simp [kernel,he]

theorem kernel_average (F : Tube) (x : Point) (f : ℝ) (s : ℤ) :
    kernel F x f s =
      𝔼 i : Fin F.levels,
        (∑ u ∈ Plane.axis F.width with F.admits i x u,
          additive (f*((s:ℝ)-u)/x.1)) / x.1 := by
  simp only [kernel,Tube.score,Complex.ofReal_expect,expect_mul,← expect_sum_comm,expect_div]
  refine expect_congr rfl fun i _ => ?_
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  split <;> simp

theorem slice_interval (i : Fin F.levels) (x : Point) (s : ℤ)
    (hx : 0 < (x.1:ℝ)) (hf : |f| ≤ x.1/2) :
    ‖(∑ u ∈ Plane.axis F.width with F.admits i x u,
          additive (f*((s:ℝ)-u)/x.1)) / x.1‖ * |f| ≤ 1/2 := by
  let V (u : ℤ) := additive (f*((s:ℝ)-u)/x.1)
  have he (u : ℤ) : V (u+1) = V u * additive (-f/x.1) := by
    unfold V
    rw [← additive_add];push_cast;congr 1;ring
  have hh : |-f/x.1| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hx,abs_neg,div_le_iff₀ hx];linarith
  have hi := interval_chord (V := V) hh (fun _ => additive_norm _) he
    ((Plane.axis F.width).filter (fun u => F.admits i x u)) (by
      intro a ha b hb k hl hu
      obtain ⟨hl',hs⟩ := mem_filter.mp ha
      obtain ⟨hu',ht⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp hl').1.trans hl,hu.trans (mem_Icc.mp hu').2⟩,check_between hs ht hl hu⟩)
  rw [norm_div,Complex.norm_intCast,abs_of_pos hx,div_mul_eq_mul_div,mul_div_assoc]
  simpa only [V,abs_div,abs_neg,abs_of_pos hx,mul_div_assoc] using hi

theorem kernel_scaled (hx : F.Short x) (hf : |f| ≤ x.1/2) (s : ℤ) :
    ‖kernel F x f s‖*|f| ≤ 1/2 := by
  rw [kernel_average]
  refine (mul_le_mul_of_nonneg_right (RCLike.norm_expect_le (K := ℂ)) (abs_nonneg _)).trans ?_
  rw [expect_mul]
  exact (expect_le_expect (fun i _ => slice_interval i x s hx.positive hf)).trans_eq
    (Fintype.expect_const _)

end
end
end Collisions.Determinant
