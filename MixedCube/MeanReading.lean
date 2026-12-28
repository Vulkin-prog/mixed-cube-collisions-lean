module

public import MixedCube.TruncatedFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Replacing inactive determinant fibres by their exact constant mode -/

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


def meanRead (m : ℕ) [NeZero m] (W : Point → Point → ℂ) (x v : Point) :=
  𝔼 i : ZMod m, W x (shift v x i.val)

theorem mean_tone (m : ℕ) [NeZero m] (x v α β : Point) :
    meanRead m (tone m α β) x v = first m α x * Zero.raw m β x v := by
  have he (i : ZMod m) : tone m α β x (shift v x i.val) =
      tone m α β x v * Spectrum.wave ((dot β x:ℤ):ZMod m) i := by
    rw [tone_move,Spectrum.wave,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold meanRead
  simp_rw [he,← mul_expect,Spectrum.wave_mean]
  unfold tone Zero.raw first
  split <;> simp

def localRead (E : Finset (Residue m)) (F : Tube) (x : Point)
    (W : Point → Point → ℂ) : ℂ :=
  if red m x ∈ E then fibre F x m W
  else meanRead m W x (base m F.det0 x) * kernel F x 0 0

def Supported (E : Finset (Residue m)) (F : Tube) (W : Point → Point → ℂ) :=
  ∀ x, primitive x → red m x ∉ E → ∀ w, det x w = F.det0 → W x w = 0

theorem Supported.live (hw : Supported R₀ F W₀) (hx : primitive x) :
    localRead R₀ F x W₀ = fibre F x m W₀ := by
  unfold localRead
  split
  · rfl
  next h =>
    have he (j : ℤ) := hw x hx h _ ((shift_det x (base m F.det0 x) j).trans (base_eq hx m _).1)
    simp [meanRead,he,fibre,rowSum,readAt,entryAt]

def fast (E : Finset (Residue m)) (F : Tube) (L : ℝ) (x α β : Point) :=
  𝔼 v : F.Sample, ∑ h ∈ retained m L, restricted E F x α β (displacement v) h

def longRead (E : Finset (Residue m)) (F : Tube) (L : ℝ) (x α β : Point) :=
  singleMode F x m α β 0 0 + fast E F L x α β

theorem tone_approx (hF : Smooth F L) (hm : (m:ℝ) ≤ L^98) (E : Finset (Residue m))
    (x α β : Point) :
    ‖localRead E F x (tone m α β) - longRead E F L x α β‖ ≤ 1/L^1100 := by
  by_cases hx : red m x ∈ E
  · have he : longRead E F L x α β = partialSum F L x m α β := by
      have hh : (0:ℤ) ∉ retained m L := by simp [retained]
      rw [longRead,partialSum,core,sum_insert hh,fast]
      simp only [single_zero,kernel_zero,Fintype.expect_const,restricted,ite_eq_left hx,expect_sum_comm]
    rw [localRead,ite_eq_left hx,he]
    exact truncated hF hm x α β
  simp only [localRead,ite_eq_right hx,mean_tone,longRead,single_zero,fast,restricted,sum_const_zero,
    Fintype.expect_const,add_zero,sub_self,norm_zero]
  positivity

end
end
end Collisions.Determinant
