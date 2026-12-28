module

public import MixedCube.ThresholdPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The average over the integer first entry at frequency zero -/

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


def kernel (F : Tube) (x : Point) (f : ℝ) (s : ℤ) : ℂ :=
  (∑ u ∈ Plane.axis F.width, (F.score x u:ℂ)*additive (f*((s:ℝ)-u)/x.1)) / x.1

theorem kernel_zero (F : Tube) (x : Point) (s : ℤ) :
    kernel F x 0 s = ∑ u ∈ Plane.axis F.width, (F.score x u:ℂ)/x.1 := by
  simp [kernel,additive_zero,sum_div]

theorem displace (F : Tube) (u : ℤ) (V : Point → ℂ) :
    (∑ x ∈ visible (square F.outer), V x * F.score x u) =
      𝔼 i, ∑ x ∈ visible (F.sectionAt u i), V x := by
  have he (i : Fin F.levels) : visible (F.sectionAt u i) =
      (visible (square F.outer)).filter fun x => F.admits i x u := by
    ext x; simp [Tube.sectionAt,and_right_comm]
  simp_rw [he,sum_filter,expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Tube.score,Complex.ofReal_expect,mul_expect]
  refine expect_congr rfl fun _ _ => ?_
  split <;> simp

variable [Fact p.Prime] [NeZero m]

def flatCost (F : Tube) (Q : Quad p) (n j : ℕ) (U : ℝ) :=
  3*F.width * (Zero.bill Q n (F.gates.card+2) j F.outer U / F.inner)

theorem at_zero (h : Zero.Ready Q H F.outer U m n j) (hh : Height F n)
    (hw : ∀ x, primitive x → det x (ω x) = F.det0) (β : Point) (s : ℤ) :
    Tests (visible (square F.outer)) (fun x => Zero.signalAt Q m β ω x * kernel F x 0 s)
      (flatCost F Q n j U) := by
  intro t
  let V (x : Point) := wave t x * (Zero.signalAt Q m β ω x / x.1)
  have he (x : Point) : wave t x * (Zero.signalAt Q m β ω x * kernel F x 0 s) =
      ∑ u ∈ Plane.axis F.width, V x * F.score x u := by
    rw [kernel_zero,mul_sum,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold V;ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [displace]
  have hb : 0 ≤ Zero.bill Q n (F.gates.card+2) j F.outer U / F.inner :=
    div_nonneg (Zero.bill_nn _ _ _ _ _ h.nn) F.inner_pos.le
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axis_size F.length) hb)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun u hu => (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun i _ => section_weight h hh hu i hw β t)).trans_eq (Fintype.expect_const _))

end
end
end Collisions.Determinant
