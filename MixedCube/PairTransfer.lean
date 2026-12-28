module

public import MixedCube.FrameTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Distinct directions and the full gain in each residue slice -/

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

structure MotionBound (G : Data d 4) (p : ℕ) (T H U M L : ℝ) : Prop where
  moves : travel p d U M ≤ L
  varies : change G p T H M (travel p d U M) ≤ saving p

theorem distinct_cross (he : a*d + b*p = (1:ℤ)) (hd : (d:ZMod p) ≠ 0)
    (hk : ((G.k*G.D:ℤ):ZMod p) ≠ 0) (hb : b₁.unblocked G.l) (hc : b₂.unblocked G.l)
    (hn : det b₁.dir b₂.dir ≠ 0) (hΨ : Annular T R H Ψ)
    (hu : ∀ i, size (G.l i) ≤ U) (hf : b₁.Fits M) (hg : b₂.Fits M)
    (hm : 0 < M) (hl : 0 ≤ L) (hl' : 2*M*R/p ≤ L)
    (ht : MotionBound G p T H U M L) (ρ : Residue d) :
    ‖cross (slice (2*L) ρ) (signal G Ψ a b) b₁ b₂‖ ≤ (slice (2*L) ρ).card *
      (coeff G b₁ ρ*coeff G b₂ ρ*(26*saving p)) := by
  simp only [cross,signal_pair]
  rw [show 26*saving p = 24*saving p+2*saving p by ring]
  refine freeze (pairCore G a b b₁ b₂) (pairWeight G Ψ b₁ b₂) (motion d G b₁ b₂) ρ
    hl (fun t => ⟨(travel_bound hu hf hg t).trans ht.moves,walk_period ..⟩)
    (fun _ hx => carry_support hΨ hf hl' hx) (pairWeight_bound hΨ _ _ _)
    (fun _ hx => pairCore_bound _ _ _ _ _ hx) ?_ (fun _ hx => travel_sum he hd hk hb hc hn hx)
  intro x t
  exact (pairWeight_change hΨ hf hg hm (by rw [add_sub_cancel_left];exact travel_bound hu hf hg t) G).trans
    (mul_le_mul_of_nonneg_left ht.varies (by norm_num))

end
end
end Collisions.Axes
