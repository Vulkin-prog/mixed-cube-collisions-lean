module

public import MixedCube.ClassSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform upper bound for every residue slice -/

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

theorem slice_axis {I : Finset ℤ} {u : ZMod d} (hd : 0 < d) (hl : (d:ℝ) ≤ L)
    (hi : ∀ i ∈ I, |(i:ℝ)| ≤ L ∧ (i:ZMod d) = u) : (I.card:ℝ) ≤ 3*L/d := by
  have hp : (0:ℝ) < d := by positivity
  have hu := hp.trans_le hl
  refine le_trans (packing (fun x : ℤ => (x:ℝ)) hp (by positivity : 0 ≤ 2*L) ?_ ?_) ?_
  · intro i h j k
    linarith [(abs_le.mp (hi _ h).1).2,(abs_le.mp (hi _ k).1).1]
  · intro i h j k hn
    exact Fibre.int_gap hn ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp
      ((hi _ k).2.trans (hi _ h).2.symm))
  · field_simp
    linarith

theorem slice_count (hd : 0 < d) (hl : (d:ℝ) ≤ L) (ρ : Residue d) :
    ((slice L ρ).card:ℝ) ≤ 9*L^2/(d:ℝ)^2 := by
  have hx : Amplification.Ways (slice L ρ) Prod.fst (3*L/d) := by
    refine slice_axis (u := ρ.1) hd hl ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨(size_fst _).trans (slice_mem.mp hi).1,congrArg Prod.fst (slice_mem.mp hi).2⟩
  have hy : Amplification.Ways (slice L ρ) Prod.snd (3*L/d) := by
    refine slice_axis (u := ρ.2) hd hl ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨(size_snd _).trans (slice_mem.mp hi).1,congrArg Prod.snd (slice_mem.mp hi).2⟩
  exact ((hx.pair hy).finish fun _ _ _ _ h => h).trans_eq (by ring)

end
end
end Collisions.Axes
