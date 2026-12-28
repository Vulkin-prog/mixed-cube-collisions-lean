module

public import MixedCube.ReciprocalLevel
public import MixedCube.PartialRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The good triples and the eight-to-one maps away from the poles -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Fact p.Prime] {c u v ξ η : ZMod p} {α β : Fin 3 → ZMod p}

def Isolated (α : Fin 3 → ZMod p) :=
  ∀ ω, ω ≠ (fun _ => false) → cubeShift α ω ≠ cubeShift α (fun _ => false)

def Regular (α : Fin 3 → ZMod p) (x : ZMod p) := ∀ ω, x+cubeShift α ω ≠ 0

def safeSet (α : Fin 3 → ZMod p) (u : ZMod p) := univ.filter (fun x => Regular α (u+x))

theorem isolated_bound (ha : Isolated α) (u z : ZMod p) :
    ((safeSet α u).filter fun x => alternating α (u+x) = z).card ≤ 8 := by
  let s := (safeSet α u).filter fun x => alternating α (u+x) = z
  have hh : Sampling.Poles.sign (ZMod p) (fun _ : Fin 3 => false) ≠ 0 := by
    simp [Sampling.Poles.sign]
  have he : Fintype.card (Fin 3 → Bool) = 8 := by simp
  rw [← card_image_of_injective s (add_right_injective u),← he]
  refine level_count hh ha z _ ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩

theorem bad_weight (h : ¬Isolated α) : 1 ≤ collisions α := by
  unfold Isolated at h
  push Not at h
  obtain ⟨ω,hω,he⟩ := h
  rw [cubeShift_false] at he
  have hm := single_le_sum (f := fun ω => if cubeShift α ω = 0 then (1:ℝ) else 0)
    (s := Finset.univ.erase (fun _ => false)) (fun _ _ => by split <;> simp)
    (mem_erase.mpr ⟨hω,mem_univ _⟩)
  rw [ite_eq_left he] at hm
  refine hm.trans_eq (sum_congr rfl fun x _ => ?_)
  split <;> simp_all

theorem weight_nonneg (α : Fin 3 → ZMod p) : 0 ≤ collisions α :=
  sum_nonneg fun _ _ => by split <;> simp

theorem weight_mean : (𝔼 α : Fin 3 → ZMod p, collisions α) ≤ 8/(p:ℝ) := by
  simpa [show (2:ℝ)^3 = 8 by norm_num] using collisions_mean 3 (ZMod p)

end
end
end Collisions.Axes
