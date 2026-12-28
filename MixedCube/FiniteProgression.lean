module

public import MixedCube.ModeProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A finite Fourier identity for the complemented progression -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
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

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable [NeZero n] {a₀ : ℤ}


theorem character_lift (a z : ℤ) (i : ZMod n) :
    additive (freq m (residueLift m a i) * -(z:ℝ) / n) =
      additive ((a:ℝ)*z/(m*n)) * ZMod.stdAddChar (i*((-z:ℤ):ZMod n)) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  let r := residueLift m a i
  have he : freq m r * -(z:ℝ) / n = ((r * -z:ℤ):ℝ) / (↑(m*n):ℝ) := by
    unfold freq;push_cast;ring
  rw [he,← additive_iff_char,Int.cast_mul,lift_cast,← Int.cast_mul,additive_iff_char]
  have hi : i*((-z:ℤ):ZMod n) = (((i.val:ℤ)* -z:ℤ):ZMod n) := by simp
  rw [hi,additive_iff_char,← additive_add]
  push_cast
  congr 1;field_simp;ring

theorem finite_progression (m n : ℕ) [NeZero m] [NeZero n] (a z : ℤ) :
    (∑ h ∈ spectrum (m*n) with activate m h a,
      additive (freq m h * -(z:ℝ) / n)) / n =
    if (n:ℤ) ∣ z then ZMod.stdAddChar (((z/n)*a:ℤ):ZMod m) else 0 := by
  rw [spectrum_sum]
  simp_rw [character_lift]
  rw [← mul_sum,FreeNumerator.char_orthogonal]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,dvd_neg]
  split
  · next hd =>
    rw [mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0),
      additive_iff_char]
    congr 1
    have hh : (z:ℝ) = ((z/n:ℤ):ℝ) * n := by exact_mod_cast (Int.ediv_mul_cancel hd).symm
    rw [hh,Int.cast_mul]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    field_simp
  · simp

end
end
end Collisions.Determinant
