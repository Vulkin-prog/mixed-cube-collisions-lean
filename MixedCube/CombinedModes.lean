module

public import MixedCube.ReadingForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The smoothed determinant sum on a single character -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks Axes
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

variable {p₁ : ℕ} [Fact p₁.Prime]

variable [Fact p.Prime]


theorem low_total (h : Zero.Ready Q H F.outer U m n j) (hh : Height F n)
    (α β : Point) :
    ‖∑ x ∈ visible (square F.outer), singleMode F x m α β 0 0 * Q.weight x‖ ≤
      flatCost F Q n j U := by
  let t : ℝ × ℝ := ((α.1:ℝ)/m,(α.2:ℝ)/m)
  have he (x : Point) : first m α x = wave t x := by
    rw [first,additive_iff_char,wave,dot]
    unfold t
    push_cast
    congr 1;ring
  refine le_trans (le_of_eq ?_) (at_zero h hh (base_coherent m F.det0).1 β 0 t)
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [single_zero,he,Zero.signalAt];ring

omit [Fact p.Prime] in
theorem fast_total (rule : ModeRule L T) (ht : 0 ≤ T) (hc : Clearance F Q L p₁ m)
    (hr : stable R₀) (α β : Point) (c : ℕ) :
    ‖∑ x ∈ visible (square F.outer), fast R₀ F L x α β * (Q.multiple c).weight x‖ ≤
      highCost F R₀ p₁ L T := by
  simp only [fast,expect_mul,sum_mul,← expect_sum_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun v _ => ?_)).trans_eq (Fintype.expect_const _))
  rw [sum_comm]
  exact oscillating rule ht hc hr (shift_inside hc.smooth v) α β c

def smoothCost (F : Tube) (Q : Quad p) (E : Finset (Residue m)) (p₁ n j : ℕ)
    (L T U : ℝ) :=
  tailCost F L + (flatCost F Q n j U + highCost F E p₁ L T)

theorem one_tone (rule : ModeRule L T) (ht : 0 ≤ T) (hc : Clearance F Q L p₁ m)
    (hr : stable R₀) (hz : Zero.Ready (Q.multiple c) H F.outer U m n j)
    (hh : Height F n) (α β : Point) :
    ‖testForm R₀ F (Q.multiple c) (tone m α β)‖ ≤
      smoothCost F (Q.multiple c) R₀ p₁ n j L T U := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    (accumulated hc.smooth hc.modulus R₀ _ α β) ?_)
  simp only [longRead,add_mul,sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (low_total hz hh α β) (fast_total rule ht hc hr α β c))

end
end
end Collisions.Determinant
