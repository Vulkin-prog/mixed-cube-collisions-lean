module

public import MixedCube.FourthMask
public import KloostermanComplements.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The energy required of a one-coordinate Fourier expansion -/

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


structure Table (d q : ℕ) [NeZero d] where
  entry : ℤ → ZMod d → ℂ
  aux : Point
  pos : 0 < q
  upper : q ≤ d
  live : ∀ t j, entry t j ≠ 0 → (q:ℤ) ∣ t
  energy : ∀ t, ∑ j, ‖entry t j‖^2 ≤ (q:ℝ)/d

variable {q : ℕ} [NeZero d] {A : Table d q} {t₀ : ℤ} {j₀ : ZMod d}


def Table.slot (A : Table d q) (Q : Quad p) (j : ZMod d) (x : Point) :=
  A.entry (dot (Q.nums 3) x) j

def arg (Q : Quad p) (z : ZMod p) := ((Q.a 3).den:ℤ) * representative z

def Table.last (A : Table d q) (Q : Quad p) (m : ℕ) (j : ZMod d) (z : ZMod p) :=
  if (m:ℤ) ∣ arg Q z then A.entry (arg Q z) j * Q.f 3 z else 0

theorem Table.attached (A : Table d q) (hq : Chart Q H) (m : ℕ) (j : ZMod d) :
    Attached Q m (A.slot Q j) (A.last Q m j) := by
  intro x hm hx
  unfold last arg slot line
  rw [ite_eq_left (hq.divides hx hm 3),form_rep (hq.den_ne 3)
    (hx 3 (mem_univ _)).1 (hx 3 (mem_univ _)).2]
  rfl

omit [Fact p.Prime] in
theorem Table.pointwise (A : Table d q) (Q : Quad p) (m : ℕ) (z : ZMod p) :
    ∑ j, ‖A.last Q m j z‖^2 ≤ (q:ℝ)/d := by
  refine le_trans (sum_le_sum (fun j _ => ?_)) (A.energy (arg Q z))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold last
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Q.unit _ _)
  simp

omit [Fact p.Prime] in
theorem Table.support (A : Table d q) (Q : Quad p) (m : ℕ) {z : ZMod p}
    (h : ∑ j, ‖A.last Q m j z‖^2 ≠ 0) : (m.lcm q:ℤ) ∣ arg Q z := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hm : (m:ℤ) ∣ arg Q z
  · have hh : A.entry (arg Q z) j ≠ 0 := fun he => hj (by simp [last,hm,he])
    rw [Int.natCast_dvd]
    exact Nat.lcm_dvd (Int.natCast_dvd.mp hm) (Int.natCast_dvd.mp (A.live _ _ hh))
  exact (hj (by simp [last,hm])).elim

end
end
end Collisions.Zero
