module

public import MixedCube.InvertedDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Variation in each of the two arguments of a projected displacement -/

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

def drift (b₁ : Frame p) (x v : Point) :=
  ((det x (b₁.pull v):ℤ):ℝ)/((quad x:ℝ)*quad v)

theorem frame_sub (b₁ : Frame p) (x y : Point) :
    b₁.apply x - b₁.apply y = b₁.apply (x-y) := by
  ext <;> simp [Frame.apply,act,dot] <;> ring

theorem drift_left (hx : 0 < size x) (hy : 0 < size y) (hz : 0 < size z) (b₁ : Frame p) :
    drift b₁ x z - drift b₁ y z =
      ((det (diff x y) (b₁.pull z):ℤ):ℝ)/((quad x:ℝ)*quad y*quad z) := by
  have he : det (diff x y) (b₁.pull z) =
      det x (b₁.pull z)*quad y - det y (b₁.pull z)*quad x := by
    simp [diff,det]
    ring
  have h₁ := quad_pos hx
  have h₂ := quad_pos hy
  have h₃ := quad_pos hz
  rw [drift,drift,he]
  push_cast
  field_simp

theorem drift_right (hx : 0 < size x) (hy : 0 < size y) (hz : 0 < size z) (b₁ : Frame p) :
    drift b₁ z x - drift b₁ z y =
      ((det z (b₁.pull (diff x y)):ℤ):ℝ)/((quad x:ℝ)*quad y*quad z) := by
  have he : det z (b₁.pull (diff x y)) =
      det z (b₁.pull x)*quad y - det z (b₁.pull y)*quad x := by
    simp [diff,det,Frame.pull,dot]
    ring
  have h₁ := quad_pos hx
  have h₂ := quad_pos hy
  have h₃ := quad_pos hz
  rw [drift,drift,he]
  push_cast
  field_simp

theorem drift_reduce (hx : 0 < size x) (hy : 0 < size y) (hz : 0 < size z)
    (hu : |U| ≤ 16*M*size (x-y)*(size x*size y*size z)) :
    |U/((quad x:ℝ)*quad y*quad z)| ≤ 16*M*size (x-y)/(size x*size y*size z) := by
  have h₁ := quad_pos hx
  have h₂ := quad_pos hy
  have h₃ := quad_pos hz
  rw [abs_div,abs_of_pos (by positivity : 0 < (quad x:ℝ)*quad y*quad z)]
  have he : (size x*size y*size z)^2 ≤ (quad x:ℝ)*quad y*quad z := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul (quad_lower _) (quad_lower _) (by positivity) h₁.le)
      (quad_lower _) (by positivity) (by positivity)
  exact ((div_le_div_of_nonneg_right hu (by positivity)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hu) (by positivity) he)).trans_eq (by field_simp)

end
end
end Collisions.Axes
