module

public import MixedCube.CornerLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Exact separation along each of the six faces of the cube -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {w : Cell p} {v₁ v₂ : Vertex} {ν : Vertex → ZMod q}

variable [NeZero q]


omit [NeZero q] in
theorem total_zero (h : Layers.Balanced ν) : ∑ v, ν v = 0 := by
  have he : univ.filter (fun v : Vertex => ¬v 0 = true) = face 0 false := by
    ext v
    simp [face]
  rw [← sum_filter_add_sum_filter_not univ (fun v : Vertex => v 0 = true),he,h 0 false,add_zero]
  exact h _ _

theorem directional_wave (h : Layers.Balanced ν) (a : Fin 3) (z : ZMod q) :
    (∏ v, wave (ν v) (if v a then z else 0)) = 1 := by
  have he (v : Vertex) : wave (ν v) (if v a then z else 0) =
      if v a then wave (ν v) z else 1 := by split <;> simp [wave]
  simp_rw [he]
  rw [← prod_filter,prod_wave]
  change wave (∑ i ∈ face a true, ν i) z = 1
  rw [h a true,wave_zero]

theorem balanced_wave (h : Layers.Balanced ν) (w : Cell q) :
    planeWave ν (cornerAt q w) = 1 := by
  simp only [planeWave,cornerAt,wave_shift,prod_mul_distrib]
  rw [prod_wave,total_zero h,wave_zero,one_mul]
  have he (v : Vertex) : wave (ν v) (cubeShift w.1 v) =
      ∏ a, wave (ν v) (if v a then w.1 a else 0) := by
    rw [wave_comm,cubeShift,← prod_wave]
    exact prod_congr rfl fun _ _ => wave_comm ..
  simp_rw [he]
  rw [Finset.prod_comm]
  exact prod_eq_one fun a _ => directional_wave h a _

theorem cube_bridge [NeZero p] (hp : 20*X < p) (hx : 0 ≤ X) :
    Bridge (cornerAt p) (cornerAt q) X Layers.Balanced := by
  refine ⟨fun _ h => ⟨_,lift_eq hp hx h _⟩,fun _ h => balanced_wave h,?_⟩
  intro ν h
  unfold Layers.Balanced at h
  push Not at h
  obtain ⟨a,b,h⟩ := h
  exact ⟨face a b,face_size ..,h,⟨_,corner_moves _ a b⟩,⟨_,corner_moves _ a b⟩⟩

end
end
end Collisions.Separate
