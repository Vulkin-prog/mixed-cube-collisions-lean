module

public import MixedCube.CharacterData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Converting each Fourier term to the projected phase exactly -/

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


def singleMode (F : Tube) (x : Point) (m : ℕ) [NeZero m] (α β : Point) (s h : ℤ) :=
  if activate m h ((dot β x:ℤ):ZMod m) then
    tone m α β x (base m F.det0 x) *
      additive (freq m h * (base m F.det0 x).1/x.1) * kernel F x (freq m h) s
  else 0

def restricted (E : Finset (Residue m)) (F : Tube) (x : Point)
    (α β : Point) (s h : ℤ) :=
  if red m x ∈ E then singleMode F x m α β s h else 0

theorem mode_weight (E : Finset (Residue m)) (F : Tube) (h : ℤ)
    (α β : Point) (Q : Quad p) (c : ℕ) (x : Point) :
    factor (modeData E F.det0 h α β Q c).l (modeData E F.det0 h α β Q c).f x =
      (Q.multiple c).weight x := by
  rw [Quad.multiple_eq,Quad.weight]
  unfold factor
  refine prod_congr rfl fun i _ => ?_
  simp only [modeData,dot_zsmul]

theorem mode_coeff (hx : primitive x) (E : Finset (Residue m)) (D₀ h : ℤ) (α β : Point) :
    coefficient E D₀ h α β (red m x) =
      if red m x ∈ E ∧ activate m h ((dot β x:ℤ):ZMod m) then
        tone m α β x (base m D₀ x) else 0 := by
  rw [coefficient,← (base_eq hx m D₀).2,red_dot,red_dot,red_dot]
  rfl

theorem mode_shift (F : Tube) (hx : F.Short x) (hp : primitive x) (m : ℕ) [NeZero m] (h s : ℤ) :
    liftPhase h m x x (base m F.det0 x) * shifted F x (freq m h) s =
      additive (freq m h * (base m F.det0 x).1/x.1) * kernel F x (freq m h) s := by
  have hh : primitive x → det x (base m F.det0 x) = F.det0 := fun h => (base_eq h _ _).1
  have he := adjust_exact hx (hh hp)
  rw [liftPhase,shifted,mul_left_comm,mul_comm (kernel ..),← additive_add]
  rw [mul_div_assoc _ ((base m F.det0 x).1:ℝ),he,freq]
  congr 2
  push_cast;ring

theorem freq_nonzero (hh : h ≠ 0) : freq m h ≠ 0 := by
  rw [freq];exact div_ne_zero (by exact_mod_cast hh) (by exact_mod_cast NeZero.ne _)

theorem envelope_inverse (hh : h ≠ 0) (m : ℕ) [NeZero m] :
    (price m h:ℂ)*((|freq m h|:ℝ):ℂ) = 1 := by
  rw [← Complex.ofReal_mul,price,inv_mul_cancel₀ (abs_ne_zero.mpr (freq_nonzero hh)),
    Complex.ofReal_one]

theorem mode_fit (hx : primitive x) (hh : h ≠ 0) (E : Finset (Residue m))
    (F : Tube) (α β : Point) (Q : Quad p) (c : ℕ) (s : ℤ) :
    restricted E F x α β s h * (Q.multiple c).weight x =
      (price m h:ℂ) * (Axes.summand (modeData E F.det0 h α β Q c) x *
        envelope F (freq m h) s x) := by
  by_cases hu : F.Short x
  · rw [Axes.summand,mode_weight,envelope]
    have he (z w : ℂ) : (price m h:ℂ) * (z * (((|freq m h|:ℝ):ℂ) * w)) = z*w := by
      rw [mul_left_comm,← mul_assoc (price m h:ℂ),envelope_inverse hh,one_mul]
    rw [he]
    simp only [modeData,mode_coeff hx,restricted,singleMode]
    by_cases h₁ : red m x ∈ E
    · simp [h₁]
      split
      · have h' := mode_shift F hu hx m h s
        linear_combination -(tone m α β x (base m F.det0 x) * (Q.multiple c).weight x) * h'
      · simp
    simp [h₁]
  rw [envelope_vanish hu]
  simp [restricted,singleMode,kernel_empty hu]

end
end
end Collisions.Determinant
