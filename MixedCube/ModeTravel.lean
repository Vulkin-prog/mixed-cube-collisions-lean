module

public import MixedCube.ModeSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Displacements fit in the frame domain at every retained scale -/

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

variable (hp : PrimeBand L p) (hS : Scaled G L T R H U)
include hp hS

theorem Scaled.inner_pos : 0 < T := lt_of_lt_of_le (pow_pos hp.pos _) hS.radius

theorem Scaled.fits_period : (d:ℝ)*p ≤ R := by
  have hl := hp.pos
  exact (mul_le_mul hS.step hp.high (by positivity) (by positivity)).trans
    ((by ring : L^98*L^2305=L^2403).le.trans
    ((pow_le_pow_right₀ hp.one (by decide : 2403 ≤ 4798)).trans (hS.radius.trans hS.outer)))

theorem Scaled.displacement : (d:ℝ)*U*p^2*L^86 ≤ T := by
  have hl := hp.pos
  have hu := hS.major
  refine le_trans ?_ hS.radius
  calc
    _ ≤ L^98*L^4*(L^2305)^2*L^86 := by
      gcongr
      · exact hS.step
      · exact hS.rows
      · exact hp.high
    _ = _ := by ring

theorem Scaled.travel (hj : 0 < J) :
    Axes.travel p d U (2*J*√p) ≤ Plane.radius p J R := by
  have hl := hp.pos
  have hn := hp.prime_pos
  have hu := hS.major
  have h₁ : 8 ≤ L^86 := by
    exact (by linarith [hp.large] : 8 ≤ L).trans (le_self_pow₀ hp.one (by decide))
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (d:ℝ)*U*p^2)).trans ((Scaled.displacement hp hS).trans hS.outer)
  rw [Axes.travel,Plane.radius,le_div_iff₀ (by positivity)]
  calc
    _ = 4*J*((d:ℝ)*U*p^2*8) := by
      rw [show 16*(p:ℝ)*d*U*(2*J*√p)*√p = 32*J*d*U*p*(√p)^2 by ring,
        Real.sq_sqrt hn.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem Scaled.phase_size [NeZero d] :
    |((G.k*G.D:ℤ):ℝ)|/((d:ℝ)*T^2) ≤ L^34 := by
  have hd := NeZero.pos d
  have ht := Scaled.inner_pos hp hS
  rw [div_le_iff₀ (by positivity)]
  exact hS.phase.trans_eq (by ring)

end
end
end Collisions.Axes
