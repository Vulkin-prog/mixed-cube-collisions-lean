module

public import MixedCube.ShiftedFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Second-column summation in a rectangular box and the sharp determinant region -/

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


def Tube.smoothValue (F : Tube) (x w : Point) :=
  𝔼 v : F.Sample, F.score x (w.1+displacement v)

theorem Tube.smooth_limits (F : Tube) (x w : Point) :
    0 ≤ F.smoothValue x w ∧ F.smoothValue x w ≤ 1 :=
  ⟨expect_nonneg fun _ _ => F.score_nonneg _ _,
    (expect_le_expect (g := fun _ => (1:ℝ)) fun _ _ => F.score_le _ _).trans_eq
      (Fintype.expect_const _)⟩

def slab (F : Tube) (R : ℝ) :=
  ((visible (square F.outer)) ×ˢ square R).filter fun z => det z.1 z.2 = F.det0

theorem mem_slab {z : Point × Point} :
    z ∈ slab F R ↔ primitive z.1 ∧ size z.1 ≤ F.outer ∧ size z.2 ≤ R ∧ det z.1 z.2 = F.det0 := by
  simp [slab,← size_le,and_assoc,and_left_comm,and_comm]

theorem sum_box (h : Smooth F L) (hr : Room F R) (W : Point → Point → ℂ) (Q : Quad p) :
    (∑ x ∈ visible (square F.outer), fibre F x m W * Q.weight x) =
      ∑ z ∈ slab F R, (F.smoothValue z.1 z.2:ℂ)*W z.1 z.2 * Q.weight z.1 := by
  rw [slab,sum_filter,sum_product]
  refine sum_congr rfl fun x hx => ?_
  have hp := (mem_visible.mp hx).2
  have he (v : F.Sample) := shifted_row hr hp (base_eq hp m F.det0).1 (shift_inside h v) W
  simp only [fibre,he,expect_sum_comm,sum_mul,Tube.smoothValue,Complex.ofReal_expect,
    expect_mul]
  rw [sum_filter]

def region (F : Tube) (R : ℝ) :=
  (slab F R).filter fun z => inRegion F.gates z.1 z.2

theorem Room.mem {z : Point × Point} (hr : Room F R) :
    z ∈ region F R ↔ primitive z.1 ∧ det z.1 z.2 = F.det0 ∧ inRegion F.gates z.1 z.2 := by
  rw [region,mem_filter,mem_slab]
  exact ⟨fun h => ⟨h.1.1,h.1.2.2.2,h.2⟩,fun ⟨hp,hd,hg⟩ =>
    ⟨⟨hp,(hr.sharp hd hg).1.2,(hr.sharp hd hg).2,hd⟩,hg⟩⟩

def sharpSum (F : Tube) (R : ℝ) (W : Point → Point → ℂ) (Q : Quad p) :=
  ∑ z ∈ region F R, W z.1 z.2 * Q.weight z.1

def discrepancy (F : Tube) (x w : Point) :=
  (if inRegion F.gates x w then (1:ℂ) else 0) - (F.smoothValue x w:ℂ)

theorem shift_cost (h : Smooth F L) (hr : Room F R) (m : ℕ) [NeZero m]
    (W : Point → Point → ℂ) (Q : Quad p) :
    sharpSum F R W Q - (∑ x ∈ visible (square F.outer), fibre F x m W * Q.weight x) =
      ∑ z ∈ slab F R, discrepancy F z.1 z.2 * W z.1 z.2 * Q.weight z.1 := by
  rw [sharpSum,region,sum_filter,sum_box h hr,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by unfold discrepancy;split <;> ring

theorem discrepancy_le (F : Tube) (x w : Point) : ‖discrepancy F x w‖ ≤ 1 := by
  obtain ⟨hl,hu⟩ := F.smooth_limits x w
  unfold discrepancy
  split
  · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - F.smoothValue x w)]
    linarith
  rw [zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  exact hu

end
end
end Collisions.Determinant
