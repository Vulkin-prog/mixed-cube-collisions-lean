module

public import MixedCube.SpectrumTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pointwise finite Fourier expansion with a uniform remainder -/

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


def fibre (F : Tube) (x : Point) (m : ℕ) [NeZero m] (W : Point → Point → ℂ) :=
  𝔼 v : F.Sample, rowSum F x (base m F.det0 x) W (displacement v)

def partialSum (F : Tube) (L : ℝ) (x : Point) (m : ℕ) [NeZero m] (α β : Point) :=
  ∑ h ∈ core m L, 𝔼 v : F.Sample, singleMode F x m α β (displacement v) h

theorem single_vanish (hx : ¬ F.Short x) (m : ℕ) [NeZero m] (α β : Point) (s h : ℤ) :
    singleMode F x m α β s h = 0 := by simp [singleMode,kernel_empty hx]

theorem fibre_vanish (hx : ¬ F.Short x) (m : ℕ) [NeZero m] (W : Point → Point → ℂ) :
    fibre F x m W = 0 := by
  have he (u : ℤ) : F.score x u = 0 :=
    by_contra (fun he => hx (F.score_support he).1)
  simp [fibre,rowSum,he]

theorem truncated (hF : Smooth F L) (hm : (m:ℝ) ≤ L^98) (x α β : Point) :
    ‖fibre F x m (tone m α β) - partialSum F L x m α β‖ ≤ 1/L^1100 := by
  by_cases hx : F.Short x
  · let n := x.1.toNat
    have hn : x.1 = (n:ℤ) := (Int.toNat_of_nonneg hx.pos.le).symm
    let _ : NeZero n := ⟨by have := hx.pos;unfold n;omega⟩
    rw [fibre,partialSum]
    simp_rw [discrete_expansion F hn,expect_sum_comm]
    rw [← sum_sdiff (common_part hF hx hn (m := m)),add_sub_cancel_right]
    exact clip_tail hF hx hn hm α β
  simp only [fibre_vanish hx,partialSum,single_vanish hx,Fintype.expect_const,sum_const_zero,sub_zero,norm_zero]
  positivity

theorem single_zero (F : Tube) (x : Point) (m : ℕ) [NeZero m] (α β : Point) (s : ℤ) :
    singleMode F x m α β s 0 =
      first m α x * Zero.raw m β x (base m F.det0 x) * kernel F x 0 s := by
  simp only [singleMode,activate,Int.cast_zero,zero_add,freq,zero_div,zero_mul,additive_zero,
    mul_one,Zero.raw,tone,first]
  split <;> simp

end
end
end Collisions.Determinant
