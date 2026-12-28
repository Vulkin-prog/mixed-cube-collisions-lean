module

public import MixedCube.OrderedAverage
public import KloostermanComplements.FiniteBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Difference of the normalized inversion map on the lattice -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

def quad (x : Point) := dot x x
def diff (x y : Point) := (quad y) • x - (quad x) • y

theorem swap_size (x : Point) : size x.swap = size x := by simp [size,max_comm]

theorem diff_first (x y : Point) :
    |((diff x y).1:ℝ)| ≤ 4*size x*size y*size (x-y) := by
  let z : Point := (y.1,-y.2)
  have he : (diff x y).1 = -(dot x z)*(x-y).1 + det x z*(x-y).2 := by
    simp only [diff,quad,dot,det,z,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,smul_eq_mul]
    ring
  have hz : size z = size y := by simp [z,size]
  have hx := size_nonneg x
  have hy := size_nonneg y
  rw [he,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg]
  exact (add_le_add (mul_le_mul (dot_bound le_rfl hz.le) (size_fst _) (abs_nonneg _) (by positivity))
    (mul_le_mul (det_bound le_rfl hz.le) (size_snd _) (abs_nonneg _) (by positivity))).trans_eq
      (by ring)

theorem diff_size (x y : Point) :
    size (diff x y) ≤ 4*size x*size y*size (x-y) := by
  refine max_size _ (diff_first x y) ?_
  have h := diff_first x.swap y.swap
  rw [show (diff x.swap y.swap).1 = (diff x y).2 by simp [diff,quad,dot,add_comm],
    ← Prod.swap_sub,swap_size,swap_size,swap_size] at h
  exact h

theorem quad_lower (x : Point) : size x^2 ≤ (quad x:ℝ) := size_sq_le _

theorem quad_pos (hx : 0 < size x) : 0 < (quad x:ℝ) :=
  lt_of_lt_of_le (by positivity) (quad_lower _)

end
end
end Collisions.Axes
