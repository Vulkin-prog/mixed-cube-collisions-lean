module

public import MixedCube.CarryWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Translation inside a prescribed residue class -/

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

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

def slice (L : ℝ) (ρ : Residue d) := (square L).filter (fun x => red d x = ρ)

theorem slice_mem : x ∈ slice L ρ ↔ size x ≤ L ∧ red d x = ρ := by
  rw [slice,mem_filter,size_le]

theorem minus_shift (x y : Point) : size (x-y) ≤ size x + size y := by
  refine max_size _ ?_ ?_
  · simp only [Prod.fst_sub,Int.cast_sub]
    exact (abs_sub ..).trans (add_le_add (size_fst _) (size_fst _))
  · simp only [Prod.snd_sub,Int.cast_sub]
    exact (abs_sub ..).trans (add_le_add (size_snd _) (size_snd _))

theorem central_slice (hl : 0 ≤ L) (hz : size z ≤ L) (hp : red d z = 0)
    (F : Point → ℂ) (hf : ∀ x, F x ≠ 0 → size x ≤ L) (ρ : Residue d) :
    (∑ x ∈ slice (2*L) ρ, F (x+z)) = ∑ x ∈ slice (2*L) ρ, F x := by
  let s := slice (2*L) ρ
  have he : slice L ρ ⊆ s := fun i hi => slice_mem.mpr
    ⟨(slice_mem.mp hi).1.trans (by linarith),(slice_mem.mp hi).2⟩
  have hm : slice L ρ ⊆ s.image (·+z) := by
    intro x hx
    refine mem_image.mpr ⟨x-z,slice_mem.mpr ⟨(minus_shift ..).trans ?_,?_⟩,sub_add_cancel ..⟩
    · linarith [(slice_mem.mp hx).1]
    · have h := red_add d (x-z) z
      rwa [sub_add_cancel,hp,add_zero,(slice_mem.mp hx).2,eq_comm] at h
  rw [← sum_image (add_left_injective z).injOn]
  refine Eq.trans (sum_subset hm ?_).symm (sum_subset he ?_)
  · intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Classical.byContradiction fun hh => hn (slice_mem.mpr
      ⟨hf _ hh,by rw [red_add,hp,add_zero];exact (slice_mem.mp hy).2⟩)
  · intro x hx hn
    exact Classical.byContradiction fun hh => hn (slice_mem.mpr ⟨hf _ hh,(slice_mem.mp hx).2⟩)

end
end
end Collisions.Axes
