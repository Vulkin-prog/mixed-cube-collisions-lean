module

public import MixedCube.MassCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A square for each residue and each band of reduced bases -/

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

def gain (p : ℕ) := (p:ℝ)^(-(1/256:ℝ))

theorem gain_sq (p : ℕ) : gain p ^ 2 = saving p := by
  rw [gain,saving,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

omit [NeZero d] in
theorem gain_pos (p : ℕ) [Fact p.Prime] : 0 < gain p := by
  have hp := (Fact.out : p.Prime).pos
  unfold gain
  positivity

structure Valid (G : Data d 4) (p : ℕ) (U : ℝ) : Prop where
  period : (d:ZMod p) ≠ 0
  freq : ((G.k*G.D:ℤ):ZMod p) ≠ 0
  size : ∀ i, Plane.size (G.l i) ≤ U
  rows : ∀ i, G.l i ≠ 0
  clear : U < (p:ℝ)

omit [NeZero d] in
theorem Valid.coprime (h : Valid G p U) : d.Coprime p :=
  ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (mt (ZMod.natCast_eq_zero_iff d p).mpr h.period)).symm

theorem slice_bound (hv : Valid G p U) (hΨ : Annular T R H Ψ)
    (he : a*d + b*p = (1:ℤ)) (hj : 1 ≤ J) (hs : Frame.Band s G.l W J)
    (hl : (d:ℝ) ≤ L) (hl' : 2*(2*J*√p)*R/p ≤ L)
    (ht : MotionBound G p T H U (2*J*√p) L) (ρ : Residue d) :
    ‖∑ x ∈ slice (2*L) ρ, G.mask p x * ∑ B ∈ s, signal G Ψ a b B x‖ ≤
      36*L^2/(d:ℝ)^2 * (331776*J^8/gain p+6*gain p*∑ B ∈ s, coeff G B ρ) := by
  have hp := (Fact.out : p.Prime).pos
  have hd := NeZero.pos d
  have hj' := zero_lt_one.trans_le hj
  have hl₀ := (Nat.cast_nonneg d (α := ℝ)).trans hl
  have hg := gain_pos p
  have hh : 0 ≤ ∑ B ∈ s, coeff G B ρ := sum_nonneg fun _ _ => coeff_nonneg ..
  have hc := slice_count hd (hl.trans (by linarith : L ≤ 2*L)) ρ
  have hu : ((slice (2*L) ρ).card:ℝ) ≤ 36*L^2/(d:ℝ)^2 := hc.trans_eq (by ring)
  refine le_trans (mass_cauchy (P := fun B C : Frame p => det B.dir C.dir = 0)
    (G.mask_bound (p := p)) (fun B => coeff_nonneg G B ρ) hg (by positivity)
    (fun B hb => B.parallel_count hj (hs.fits _ hb) hs.fits)
    (fun B _ C _ => coarse_cross G hΨ a b B C _ _) ?_)
      (mul_le_mul_of_nonneg_right hu (by positivity))
  intro B hB C hC hn
  rw [gain_sq]
  exact distinct_cross he hv.period hv.freq (hs.good _ hB) (hs.good _ hC) hn hΨ hv.size
    (hs.fits _ hB) (hs.fits _ hC) (by positivity) hl₀ hl' ht ρ

end
end
end Collisions.Axes
