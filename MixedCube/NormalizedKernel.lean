module

public import MixedCube.KernelBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Annular weights for every retained frequency -/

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


def envelope (F : Tube) (f : ℝ) (s : ℤ) (x : Point) := ((|f|:ℝ):ℂ)*shifted F x f s

theorem Smooth.low (h : Smooth F L) (hx : F.Short x) (hf : |f| ≤ L^25) :
    |f| < (x.1:ℝ)/2 := by
  have hp := h.pos
  have he := (pow_le_pow_right₀ h.one (by decide : 26 ≤ 4798)).trans (h.radius.trans hx.1)
  rw [show (26:ℕ) = 25+1 from rfl,pow_succ] at he
  nlinarith [mul_pos (pow_pos hp 25) (show 0 < L-2 by linarith [h.large])]

theorem envelope_vanish (hx : ¬ F.Short x) (f : ℝ) (s : ℤ) : envelope F f s x = 0 := by
  rw [envelope,shifted,kernel_empty hx,zero_mul,mul_zero]

theorem Smooth.envelope_bound (h : Smooth F L) (hf : |f| ≤ L^25) (s : ℤ) (x : Point) :
    ‖envelope F f s x‖ ≤ 1/2 := by
  by_cases hx : F.Short x
  · rw [envelope,shifted,norm_mul,norm_mul,additive_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_abs,mul_comm]
    exact kernel_scaled hx (h.low hx hf).le s
  rw [envelope_vanish hx,norm_zero]; norm_num

theorem Smooth.envelope_lip (h : Smooth F L) (hf : |f| ≤ L^25) (hs : |(s:ℝ)| ≤ F.width)
    (hx : F.Short x) (y : Point) :
    ‖envelope F f s x - envelope F f s y‖ ≤ L^55/F.inner*size (x-y) := by
  have hh := F.inner_pos
  have hl := h.pos
  have hv := motion_nn F x y
  rw [show L^55/F.inner*size (x-y) = L^55*motion F x y by unfold motion;ring]
  by_cases he : size (x-y) ≤ F.inner/2
  · rw [envelope,envelope,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
    refine (mul_le_mul hf (h.shifted_lip hx (raised hx he) hs hf) (norm_nonneg _) (by positivity)).trans ?_
    have hw := mul_le_mul_of_nonneg_left (show 411 ≤ L by linarith [h.large])
      (by positivity : 0 ≤ L^54 * motion F x y)
    convert hw using 1 <;> ring
  have h₀ : 1/2 ≤ motion F x y := (le_div_iff₀ hh).mpr (by linarith)
  have ht := (norm_sub_le ..).trans (add_le_add (h.envelope_bound hf s x) (h.envelope_bound hf s y))
  have hg : 2 ≤ L^55 := (by linarith [h.large] : 2 ≤ L).trans (le_self_pow₀ h.one (by decide))
  exact ht.trans ((by norm_num : (1:ℝ)/2+1/2 ≤ 2*(1/2)).trans
    (mul_le_mul hg h₀ (by norm_num) (by linarith)))

theorem Smooth.annular (h : Smooth F L) (hf : |f| ≤ L^25) (hs : |(s:ℝ)| ≤ F.width) :
    Axes.Annular F.inner F.outer (L^55) (envelope F f s) := by
  refine ⟨F.inner_pos,pow_nonneg h.pos.le _,fun x => (h.envelope_bound hf s x).trans
    (by norm_num),?_,?_⟩
  · intro x hx
    have hh : F.Short x := by_contra (fun he => hx (envelope_vanish he _ _))
    exact ⟨hh.size_bound,hh.2⟩
  intro x y
  by_cases hx : F.Short x
  · exact h.envelope_lip hf hs hx _
  by_cases hy : F.Short y
  · rw [norm_sub_rev,dist_symm]
    exact h.envelope_lip hf hs hy _
  rw [envelope_vanish hx,envelope_vanish hy,sub_zero,norm_zero]
  exact mul_nonneg (div_nonneg (pow_nonneg h.pos.le _) F.inner_pos.le) (size_nonneg _)

end
end
end Collisions.Determinant
