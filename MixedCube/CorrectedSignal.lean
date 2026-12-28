module

public import MixedCube.SliceCount
public import MixedCube.Freeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Pulling the summand back with the real correction retained -/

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

def signal [NeZero d] [Fact p.Prime] (G : Data d 4) (Ψ : Point → ℂ) (a b : ℤ) (B : Frame p) (x : Point) :=
  G.main a b B x * carried G Ψ B x

def pairWeight (G : Data d 4) (Ψ : Point → ℂ) (B C : Frame p) (x : Point) :=
  carried G Ψ B x * star (carried G Ψ C x)

theorem carried_bound (hΨ : Annular T R H Ψ) (G : Data d 4) (B : Frame p) (x : Point) :
    ‖carried G Ψ B x‖ ≤ 1 := (carried_norm ..).le.trans (hΨ.bound _)

theorem pairWeight_bound (hΨ : Annular T R H Ψ) (G : Data d 4) (B C : Frame p) (x : Point) :
    ‖pairWeight G Ψ B C x‖ ≤ 1 := by
  rw [pairWeight,norm_mul,norm_star]
  exact unit_mul (carried_bound hΨ _ _ _) (norm_nonneg _) (carried_bound hΨ _ _ _)

theorem pairWeight_change (hΨ : Annular T R H Ψ) (hf : b₁.Fits M) (hg : b₂.Fits M)
    (hm : 0 < M) (hw : size (x-y) ≤ W) (G : Data d 4) :
    ‖pairWeight G Ψ b₁ b₂ x - pairWeight G Ψ b₁ b₂ y‖ ≤ 2*change G p T H M W := by
  rw [pairWeight,pairWeight,two_mul]
  refine (variation_product ((norm_star _).le.trans (carried_bound hΨ ..))
    (carried_bound hΨ ..)).trans (add_le_add (carried_change hΨ hf hm hw G) ?_)
  rw [← star_sub,norm_star]
  exact carried_change hΨ hg hm hw G

variable [Fact p.Prime] [NeZero d]

theorem corrected_line (hΨ : Annular T R H Ψ) (G : Data d 4)
    (he : a*d + b*p = (1:ℤ)) (hf : b₁.Fits (2*J*√p)) (hl : 2*(2*J*√p)*R/p ≤ L) :
    ∑ y ∈ b₁.points (square R), summand G y*Ψ y =
      ∑ x ∈ square L, G.mask p x * signal G Ψ a b b₁ x := by
  rw [b₁.pull_sum (Subset.refl _) hf hl]
  refine sum_subset_zero_on_sdiff (fun x hx => (b₁.mem_inputs.mp hx).1) ?_ ?_
  · intro x hx
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    have hu : ¬ (b₁.apply x ∈ square R ∧ primitive (b₁.apply x)) :=
      fun h => hn (b₁.mem_inputs.mpr ⟨hl,h⟩)
    by_cases hw : Ψ (b₁.apply x) = 0
    · simp [signal,carried,hw]
    have hz := G.signal_zero a b hu
    rw [Data.signal,ite_eq_left (size_le.mp (hΨ.support _ hw).2)] at hz
    rw [signal,← mul_assoc,hz,zero_mul]
  · intro x hx
    have hm := (b₁.mem_inputs.mp hx).2.2
    rw [term_exact G he hm,Data.mask,ite_eq_left (b₁.primitive_of_apply hm),signal,carried]
    ring

end
end
end Collisions.Axes
