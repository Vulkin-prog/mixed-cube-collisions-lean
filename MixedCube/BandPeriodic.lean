module

public import MixedCube.SliceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summation over the full periodic weight -/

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

theorem slice_decompose (F : Point → ℂ) (L : ℝ) (d : ℕ) [NeZero d] :
    (∑ x ∈ square L, F x) = ∑ ρ : Residue d, ∑ x ∈ slice L ρ, F x :=
  (sum_fiberwise (square L) (red d) F).symm

theorem band_expression (hΨ : Annular T R H Ψ) (he : a*d + b*p = (1:ℤ))
    (hs : Frame.Band s G.l W J)
    (hl : 2*(2*J*√p)*R/p ≤ L) :
    (∑ B ∈ s, ∑ y ∈ B.points (square R), summand G y*Ψ y) =
      ∑ ρ : Residue d, ∑ x ∈ slice L ρ, G.mask p x * ∑ B ∈ s, signal G Ψ a b B x := by
  rw [← slice_decompose]
  simp_rw [mul_sum]
  rw [sum_comm (s := square L)]
  exact sum_congr rfl fun B hB => corrected_line hΨ G he (hs.fits _ hB) hl

theorem band_mass (hv : Valid G p U) (hΨ : Annular T R H Ψ)
    (he : a*d + b*p = (1:ℤ)) (hj : 1 ≤ J) (hs : Frame.Band s G.l W J)
    (hl : (d:ℝ) ≤ L) (hl' : 2*(2*J*√p)*R/p ≤ L)
    (ht : MotionBound G p T H U (2*J*√p) L) :
    ‖∑ B ∈ s, ∑ y ∈ B.points (square R), summand G y*Ψ y‖ ≤
      36*L^2*(331776*J^8/gain p+6*gain p*s.card*mass G) := by
  have hd := NeZero.pos d
  have hp := gain_pos p
  have hL : L ≤ 2*L := by linarith [(Nat.cast_nonneg d (α := ℝ)).trans hl]
  rw [band_expression hΨ he hs (hl'.trans hL)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun ρ _ =>
    slice_bound hv hΨ he hj hs hl hl' ht ρ)).trans_eq ?_)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,coeff_sum _ _ hv.coprime]
  simp only [card_univ,Residue,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  field_simp

end
end
end Collisions.Axes
