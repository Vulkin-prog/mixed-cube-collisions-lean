module

public import MixedCube.ShiftAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform decay of the high-frequency tail -/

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

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}


theorem kernel_shift (F : Tube) (x : Point) (f : ℝ) (s : ℤ) :
    kernel F x f s = kernel F x f 0 * additive ((f/x.1)*s) := by
  rw [kernel,kernel,div_mul_eq_mul_div,sum_mul]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc,← additive_add,Int.cast_zero];congr 2;ring

theorem single_shift (F : Tube) (x : Point) (m : ℕ) [NeZero m] (α β : Point) (s h : ℤ) :
    singleMode F x m α β s h =
      singleMode F x m α β 0 h * additive ((freq m h/x.1)*s) := by
  unfold singleMode
  split
  · rw [kernel_shift F x _ s];simp only [mul_assoc]
  · rw [zero_mul]

theorem mean_shift (F : Tube) (x : Point) (m : ℕ) [NeZero m] (α β : Point) (h : ℤ) :
    (𝔼 v : F.Sample, singleMode F x m α β (displacement v) h) =
      singleMode F x m α β 0 h * meanStep F.step (freq m h/x.1)^F.depth := by
  simp_rw [single_shift F x m α β (displacement _),← mul_expect,mean_power]

theorem Smooth.tail (hF : Smooth F L) (hx : F.Short x) (ht : L^25 < |f|)
    (hu : |f| ≤ x.1/2) : ‖meanStep F.step (f/x.1)‖ ≤ 1/L := by
  have hp := hF.pos
  have hh := hx.positive
  have hw : |f/x.1| ≤ 1/2 := by rw [abs_div,abs_of_pos hh,div_le_iff₀ hh];linarith
  have h₀ := mean_bound F.step hw
  rw [abs_div,abs_of_pos hh,← mul_div_assoc,div_le_iff₀ hh,mul_assoc] at h₀
  have hr : (x.1:ℝ) ≤ L^4802 := (le_abs_self _).trans ((size_fst _).trans (hx.2.trans hF.box))
  have hs : L^4803 ≤ F.step*|f| := by
    rw [show (4803:ℕ) = 4778+25 from rfl,pow_add]
    exact mul_le_mul hF.stride ht.le (by positivity) (by positivity)
  have he := (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans h₀
  rw [show (4803:ℕ) = 4802+1 from rfl,pow_succ,mul_comm (L^4802),← mul_assoc] at he
  rw [le_div_iff₀ hp]
  exact (mul_le_mul_iff_left₀ (pow_pos hp 4802)).mp (by rw [one_mul];linarith)

theorem tone_norm (m : ℕ) [NeZero m] (α β x v : Point) : ‖tone m α β x v‖ = 1 := by
  simp [tone,first,AddChar.norm_apply]

theorem Smooth.tail_mode (hF : Smooth F L) (hx : F.Short x) (ht : L^25 < |freq m h|)
    (hu : |freq m h| ≤ x.1/2) (α β : Point) :
    ‖𝔼 v : F.Sample, singleMode F x m α β (displacement v) h‖ ≤ 1/L^6000 := by
  have hp := hF.one
  have ha : ‖singleMode F x m α β 0 h‖ ≤ 1 := by
    unfold singleMode
    split
    · rw [norm_mul,norm_mul,tone_norm,additive_norm,one_mul,one_mul]
      have ht' := (one_le_pow₀ hp).trans ht.le
      exact (le_mul_of_one_le_right (norm_nonneg _) ht').trans
        ((kernel_scaled hx hu 0).trans (by norm_num))
    simp
  rw [mean_shift,norm_mul,norm_pow,hF.depth]
  exact ((mul_le_of_le_one_left (by positivity) ha).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hF.tail hx ht hu) 6000)).trans_eq (by rw [div_pow,one_pow])

end
end
end Collisions.Determinant
