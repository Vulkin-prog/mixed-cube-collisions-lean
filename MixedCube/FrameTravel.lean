module

public import MixedCube.PairInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Bounds for all eight simultaneous shifts in frame coordinates -/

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

def travel (p d : ℕ) (U M : ℝ) := 16*p*d*U*M

def motion (d : ℕ) (G : Data d 4) (B C : Frame p) :=
  displacement d B.dir C.dir (G.rows B) (G.rows C)

omit [NeZero d] in
theorem travel_bound (hu : ∀ i, size (G.l i) ≤ U) (hf : b₁.Fits M) (hg : b₂.Fits M)
    (t : Fin 8 → ZMod p) : size (motion d G b₁ b₂ t) ≤ travel p d U M := by
  have hw (i) : order (G.rows b₁) (G.rows b₂) i ∈ square (2*U*M) :=
    order_all (P := fun y => y ∈ square (2*U*M))
      (fun i => size_le.mp (hf.pull (hu i))) (fun i => size_le.mp (hg.pull (hu i))) i
  refine (size_le.mpr (walk_size d (aiming b₁.dir b₂.dir) hw t)).trans_eq ?_
  unfold travel
  push_cast
  ring

theorem travel_sum (he : a*d + b*p = (1:ℤ)) (hd : (d:ZMod p) ≠ 0)
    (hk : ((G.k*G.D:ℤ):ZMod p) ≠ 0) (hb : b₁.unblocked G.l) (hc : b₂.unblocked G.l)
    (hn : det b₁.dir b₂.dir ≠ 0) (hx : red d x = ρ) :
    ‖𝔼 t, pairCore G a b b₁ b₂ (x+motion d G b₁ b₂ t)‖ ≤
      coeff G b₁ ρ*coeff G b₂ ρ*(24*saving p) := by
  have hn' : det b₂.dir b₁.dir ≠ 0 := by rw [det_swap];exact neg_ne_zero.mpr hn
  rw [← multiplier_norm G b b₁ b₂,← hx]
  exact complete_pair hd (b₁.aligned hn hb) (b₂.aligned hn' hc)
    G.hf G.mirrored_small (G.coefficient_ne he hk hn) x (G.multiplier b b₁ b₂)

omit [NeZero d] in
theorem carry_support (hΨ : Annular T R H Ψ) (hf : b₁.Fits M)
    (hl : 2*M*R/p ≤ L) (hx : pairWeight G Ψ b₁ b₂ x ≠ 0) : size x ≤ L :=
  (hf.preimage (hΨ.support _ (left_ne_zero_of_mul (left_ne_zero_of_mul hx))).2).trans hl

end
end
end Collisions.Axes
