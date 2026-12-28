module

public import MixedCube.OrderWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The reciprocal Jacobian and the complete arithmetic weight at zero -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {F G : ZMod p → ℂ} {Q : Quad p} {s : Finset Point}
  {t : ℝ × ℝ} {u v w l : Residue p} {A : Form} {a₁ a₂ a₃ : Point}

variable {V : Point → ℂ} {i : Fin 4} {A₀ : ℝ × ℝ × ℝ} {h₃ h₄ : ZMod p → ℂ}

variable [NeZero m] {β : Point} {D₀ : ℤ} {ω : Point → Point}


theorem Ready.weighted (h : Ready Q H R U m n j) (hs : Piece R n k s)
    (ht : 0 < X) (hx : ∀ x ∈ s, X ≤ (x.1:ℝ))
    (hw : ∀ x, primitive x → det x (ω x) = D₀) (β : Point) :
    Tests (visible s) (fun x => signalAt Q m β ω x / x.1) (bill Q n (k+1) j R U / X) := by
  intro t
  let V (x : Point) := wave t x * signalAt Q m β ω x
  have hc (x : Point) (hx' : x ∈ visible s) : X ≤ (x.1:ℝ) := hx x (mem_visible.mp hx').1
  have hh (a : ℤ) :
      ‖∑ x ∈ visible s with x.1 < a, V x‖ ≤ bill Q n (k+1) j R U := by
    have hr : R ≤ n := le_trans (le_add_of_nonneg_right (by positivity)) h.size
    have hz (x : Point) (he : x ∈ s.filter fun z => z.1 < a) : x ≠ 0 := by
      have hp := ht.trans_le (hx x (mem_filter.mp he).1)
      rintro rfl;simp at hp
    have he : (visible s).filter (fun x => x.1 < a) =
        visible (s.filter fun x => x.1 < a) := by ext x; simp [and_right_comm]
    rw [he];exact h.zero (hs.clip hr a) hz hw β t
  have ho := order_sum (a₀ := Prod.fst) (g := fun x => (x.1:ℝ)⁻¹)
    (bill_nn Q n (k+1) j R h.nn) (inv_nonneg.mpr ht.le)
    (fun x hx' => ⟨inv_nonneg.mpr (ht.le.trans (hc _ hx')),inv_anti₀ ht (hc _ hx')⟩)
    (fun x h₁ y _ hy => (inv_anti₀ (ht.trans_le (hc _ h₁))
      (Int.cast_le.mpr hy))) hh
  rw [div_eq_inv_mul]
  refine le_trans (le_of_eq ?_) ho
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold V
  push_cast;ring

end
end
end Collisions.Zero
