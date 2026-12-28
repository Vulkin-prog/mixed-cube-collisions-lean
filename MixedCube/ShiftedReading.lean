module

public import MixedCube.FiniteProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Evaluating a character on one lattice progression -/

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


def entryAt (x v : Point) (t : ℤ) := shift v x ((t-v.1)/x.1)

def readAt (W : Point → Point → ℂ) (x v : Point) (t : ℤ) :=
  if x.1 ∣ t-v.1 then W x (entryAt x v t) else 0

def rowSum (F : Tube) (x v : Point) (W : Point → Point → ℂ) (s : ℤ) :=
  ∑ u ∈ Plane.axis F.width, (F.score x u:ℂ)*readAt W x v (u-s)

theorem tone_move (m : ℕ) [NeZero m] (α β x v : Point) (j : ℤ) :
    tone m α β x (shift v x j) =
      tone m α β x v * ZMod.stdAddChar ((j*dot β x:ℤ):ZMod m) := by
  simp only [tone,first,shift_eval,Int.cast_add,AddChar.map_add_eq_mul,mul_assoc]

theorem entry_formula (hx : x.1 = (n:ℤ)) [NeZero n] (m : ℕ) [NeZero m] (α β v : Point) (t : ℤ) :
    readAt (tone m α β) x v t =
      tone m α β x v *
      ((∑ h ∈ spectrum (m*n) with activate m h ((dot β x:ℤ):ZMod m),
        additive (freq m h * -((t-v.1:ℤ):ℝ) / n)) / n) := by
  rw [finite_progression,readAt,entryAt,tone_move,hx]
  split <;> simp

theorem shift_single (F : Tube) (x : Point) (m : ℕ) [NeZero m] (α β : Point) (s h : ℤ)
    (hh : activate m h ((dot β x:ℤ):ZMod m)) :
    singleMode F x m α β s h =
    ∑ u ∈ Plane.axis F.width, (F.score x u:ℂ) * (tone m α β x (base m F.det0 x) *
      (additive (freq m h * -((u-s-(base m F.det0 x).1:ℤ):ℝ)/x.1) / x.1)) := by
  rw [singleMode,ite_eq_left hh,kernel,sum_div,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he : freq m h * -((u-s-(base m F.det0 x).1:ℤ):ℝ)/x.1 =
      freq m h * (base m F.det0 x).1/x.1 + freq m h*((s:ℝ)-u)/x.1 := by push_cast;ring
  rw [he,additive_add];ring

theorem discrete_expansion (F : Tube) (hx : x.1 = (n:ℤ)) [NeZero n] (m : ℕ) [NeZero m]
    (α β : Point) (s : ℤ) :
    rowSum F x (base m F.det0 x) (tone m α β) s =
      ∑ h ∈ spectrum (m*n), singleMode F x m α β s h := by
  symm
  have he : (∑ h ∈ spectrum (m*n), singleMode F x m α β s h) =
      ∑ h ∈ spectrum (m*n) with activate m h ((dot β x:ℤ):ZMod m), singleMode F x m α β s h :=
    (sum_subset (filter_subset _ _) (fun h hh hn => ite_eq_right
      (fun hh' => hn (mem_filter.mpr ⟨hh,hh'⟩)))).symm
  rw [he]
  refine Eq.trans (sum_congr rfl (fun h hh => shift_single F x m α β s h (mem_filter.mp hh).2)) ?_
  rw [sum_comm]
  unfold rowSum
  refine sum_congr rfl fun u _ => ?_
  rw [entry_formula hx,← mul_sum,← mul_sum,← sum_div]
  simp only [hx,Int.cast_natCast]

end
end
end Collisions.Determinant
