module

public import MixedCube.HighBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform lifting of residue classes with a separate period for every pair -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

variable {α β : ZMod o} {γ : Residue o} {F : Finset (Residue o)} {a₁ a₂ : ℕ}

def highLift (z : ℤ) (α : ZMod o) (i : ℕ) : ℤ :=
  z+1+(α-(z:ZMod o)-1).val+i*o

theorem highLift_red [NeZero o] (z : ℤ) (α : ZMod o) (i : ℕ) :
    (highLift z α i:ZMod o) = α := by
  simp only [highLift,Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,add_zero]
  ring

theorem highLift_inj [NeZero o] (z : ℤ) (α : ZMod o) :
    Function.Injective (highLift z α) := by
  intro i j he
  unfold highLift at he
  exact Int.ofNat_inj.mp (mul_right_cancel₀ (by exact_mod_cast NeZero.ne o : (o:ℤ) ≠ 0)
    (add_left_cancel he))

theorem highLift_mem [NeZero o] (z : ℤ) (α : ZMod o) (he : o ≤ e)
    (hi : a₁ ∈ range (e/o+1)) : highLift z α a₁ ∈ sample z e := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right o (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    (Nat.div_mul_le_self e o)
  have hu : (a₁:ℤ)*o ≤ e := by exact_mod_cast ht
  have hv := ZMod.val_lt (α-(z:ZMod o)-1)
  unfold highLift sample
  rw [mem_Icc]
  omega

def representatives (Y : ℝ) (v : Residue o × ℕ × ℕ) : Point :=
  (highLift 0 v.1.1 v.2.1, highLift ⌊Y^7⌋ v.1.2 v.2.2)

theorem representatives_red [NeZero o] (Y : ℝ) (v : Residue o × ℕ × ℕ) :
    red o (representatives Y v) = v.1 := by
  simp only [red,representatives,highLift_red]

theorem representatives_inj [NeZero o] (Y : ℝ) :
    Function.Injective (representatives (o := o) Y) := by
  rintro ⟨a,i,j⟩ ⟨b,k,l⟩ he
  have hf : a = b := by
    simpa only [representatives_red] using congrArg (red o) he
  subst b
  simp only [representatives,Prod.mk.injEq] at he ⊢
  exact ⟨trivial,highLift_inj _ _ he.1,highLift_inj _ _ he.2⟩

theorem representatives_mem [NeZero o] (he : o ≤ e) (Y : ℝ)
    {v : Residue o × ℕ × ℕ}
    (hv : v ∈ F ×ˢ (range (e/o+1) ×ˢ range (e/o+1))) :
    representatives Y v ∈ highBox Y e := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hv).2
  exact mem_product.mpr ⟨highLift_mem _ _ he h₁,highLift_mem _ _ he h₂⟩

end
end
end Collisions.Column
