module

public import MixedCube.PeriodicMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact pair identity and trivial bound in a residue slice -/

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

variable [Fact p.Prime] [NeZero d]

def pairCore (G : Data d 4) (a b : ℤ) (B C : Frame p) :=
  pairTerm B.dir C.dir (G.rows B) (G.rows C) G.f G.mirrored
    (G.multiplier b B C) ZMod.stdAddChar (G.coefficient a B C)

theorem signal_pair (G : Data d 4) (Ψ : Point → ℂ) (a b : ℤ) (B C : Frame p) (x : Point) :
    signal G Ψ a b B x * star (signal G Ψ a b C x) =
    pairCore G a b B C x * pairWeight G Ψ B C x := by
  let t := ({B.apply x,C.apply x} : Finset Point)
  have he := G.signal_pair a b t B C (x := x) (by simp [t]) (by simp [t])
  simp only [Data.signal,ite_eq_left (show B.apply x ∈ t by simp [t]),
    ite_eq_left (show C.apply x ∈ t by simp [t])] at he
  rw [signal,signal,pairCore,← he,pairWeight,star_mul]
  ring

omit [Fact p.Prime] in
theorem multiplier_norm (G : Data d 4) (b : ℤ) (B C : Frame p) (ρ : Residue d) :
    ‖G.multiplier b B C ρ‖ = coeff G B ρ*coeff G C ρ := by
  rw [Data.multiplier,norm_mul,norm_star,periodic_norm,periodic_norm]

theorem pairCore_bound (G : Data d 4) (a b : ℤ) (B C : Frame p) (hx : red d x = ρ) :
    ‖pairCore G a b B C x‖ ≤ coeff G B ρ*coeff G C ρ := by
  rw [pairCore,pairTerm,norm_mul,hx,multiplier_norm]
  refine mul_le_of_le_one_right (mul_nonneg (coeff_nonneg ..) (coeff_nonneg ..)) ?_
  rw [norm_mul,norm_mul]
  exact unit_mul (kernel_bound ..) (by positivity)
    (unit_mul (G.hf.factor_bound ..) (norm_nonneg _) (G.mirrored_small.factor_bound ..))

theorem coarse_cross (G : Data d 4) (hΨ : Annular T R H Ψ) (a b : ℤ)
    (B C : Frame p) (L : ℝ) (ρ : Residue d) :
    ‖cross (slice L ρ) (signal G Ψ a b) B C‖ ≤ (slice L ρ).card * coeff G B ρ := by
  refine bounded_sum _ _ _ fun x hx => ?_
  rw [signal_pair,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pairWeight_bound hΨ ..)).trans
    ((pairCore_bound _ _ _ _ _ (slice_mem.mp hx).2).trans
      (mul_le_of_le_one_right (coeff_nonneg ..) (coeff_le ..)))

end
end
end Collisions.Axes
