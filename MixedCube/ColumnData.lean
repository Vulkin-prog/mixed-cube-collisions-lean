module

public import MixedCube.LiveRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The two columns, determinant, and common divisor conditions -/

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

namespace Live
variable (h₁ : Live w G R z₃)
include h₁


omit h₁ in
theorem common_left : ((pairTag w z₃).common:ℤ) ∣ z₃.1.r := Int.gcd_dvd_left ..
omit h₁ in
theorem common_right : ((pairTag w z₃).common:ℤ) ∣ z₃.2.r := Int.gcd_dvd_right ..

theorem common_gap : ((pairTag w z₃).common:ℤ) ∣ z₃.1.p-z₃.2.p := by
  apply (h₁.fst.sr.symm.of_isCoprime_of_dvd_left (common_left (w := w) (z₃ := z₃))).dvd_of_dvd_mul_left
  rw [show z₃.1.s*(z₃.1.p-z₃.2.p) = z₃.1.r*z₃.1.n-z₃.2.r*z₃.2.n
    by linarith [h₁.fst.line,h₁.line_snd]]
  exact dvd_sub (dvd_mul_of_dvd_left (common_left (w := w) (z₃ := z₃)) _) (dvd_mul_of_dvd_left (common_right (w := w) (z₃ := z₃)) _)

theorem common_minor : ((pairTag w z₃).common:ℤ) ∣ minor z₃ := by
  apply (h₁.fst.lr.symm.of_isCoprime_of_dvd_left (common_left (w := w) (z₃ := z₃))).dvd_of_dvd_mul_left
  rw [← h₁.minor_eq.2]
  exact dvd_sub (dvd_mul_of_dvd_right (common_right (w := w) (z₃ := z₃)) _) (dvd_mul_of_dvd_right (common_left (w := w) (z₃ := z₃)) _)

theorem b_snd : z₃.2.b w = z₃.2.j w*z₃.1.t+z₃.2.r*z₃.1.u w := by
  rw [Row.b,h₁.t_eq,h₁.u_eq]

theorem den : (pairTag w z₃).minor ≠ 0 :=
  h₁.minor_eq.2.symm ▸ mul_ne_zero h₁.fst.lp.ne' h₁.dne

theorem col_one : (pairTag w z₃).cross (Xcol z₃) = minor z₃*z₃.1.s := h₁.minor_eq.1

theorem col_two : (pairTag w z₃).cross (Zcol w z₃) = (pairTag w z₃).minor*z₃.1.t := by
  simp only [Pattern.cross,Zcol,pairTag,Row.arm,Pattern.minor,h₁.b_snd]
  rw [Row.b];ring

theorem solve_u :
    det (pairTag w z₃).offsets (Zcol w z₃) = (pairTag w z₃).minor*z₃.1.u w := by
  simp only [det,Zcol,Pattern.offsets,pairTag,Row.arm,Pattern.minor,h₁.b_snd]
  rw [Row.b];ring

theorem solve_v :
    det (pairTag w z₃).offsets (Xcol z₃) = minor z₃*z₃.1.v w := by
  apply mul_left_cancel₀ h₁.fst.lp.ne'
  rw [← mul_assoc z₃.1.l,← h₁.minor_eq.2]
  simp only [det,Xcol,Pattern.offsets,pairTag,Row.arm,Pattern.minor]
  linear_combination z₃.1.j w*h₁.j_snd - z₃.2.j w*h₁.fst.j_eq

theorem determinant :
    det (Xcol z₃) (Zcol w z₃) = w.a*minor z₃ := by
  have he : z₃.1.s*z₃.2.b w = z₃.1.t*z₃.1.l*z₃.2.m+w.a*z₃.2.r := by
    simpa only [h₁.s_eq,h₁.t_eq,h₁.l_eq] using h₁.snd.entry_eq
  apply mul_left_cancel₀ h₁.fst.sp.ne'
  simp only [det,Xcol,Zcol]
  have hm := h₁.minor_eq.1
  unfold firstMinor at hm
  linear_combination z₃.1.m*he - z₃.2.m*h₁.fst.entry_eq + w.a*hm

theorem actual_rows : dot (pairTag w z₃).first (Zcol w z₃) =
      (pairTag w z₃).minor * (z₃.1.p*z₃.1.y) ∧
    dot (pairTag w z₃).last (Zcol w z₃) = (pairTag w z₃).minor * (z₃.2.p*z₃.2.y) := by
  have he := row_eval _ _ h₁.col_two
  have ht := h₁.snd.exit_eq
  rw [h₁.t_eq] at ht
  simp only [Zcol,pairTag,Row.arm,h₁.fst.exit_eq,ht] at he ⊢
  exact he

end Live

end
end
end Collisions.Bilinear
