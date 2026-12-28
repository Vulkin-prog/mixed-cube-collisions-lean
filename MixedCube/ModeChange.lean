module

public import MixedCube.ModeTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The first difference of the real weight suffices -/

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

theorem change_eq [NeZero d] (hp : 0 < (p:ℝ)) (ht : 0 < T) (G : Data d 4)
    (J U H : ℝ) :
    change G p T H (2*J*√p) (travel p d U (2*J*√p)) =
      (128*H*J^2 + 65536*π*(|((G.k*G.D:ℤ):ℝ)|/((d:ℝ)*T^2))*J^4)*((d:ℝ)*U*p^2)/T := by
  have hd := NeZero.pos d
  rw [change,travel,ratioK,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)*p)]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le,show (√(p:ℝ))^4 = (p:ℝ)^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]]
  ring

variable (hp : PrimeBand L p) (hS : Scaled G L T R H U)
include hp hS

theorem scaled_cost [NeZero d] (hj : 0 < J) (hw : J ≤ L^5) :
    128*H*J^2 + 65536*π*(|((G.k*G.D:ℤ):ℝ)|/((d:ℝ)*T^2))*J^4 ≤ L^67 := by
  have hl := hp.pos
  have h₁ : 128*H*J^2 ≤ 128*L^55*(L^5)^2 := by gcongr;exact hS.weight
  have h₂ : 65536*π*(|((G.k*G.D:ℤ):ℝ)|/((d:ℝ)*T^2))*J^4 ≤
      65536*4*L^34*(L^5)^4 := by
    gcongr
    · exact Real.pi_le_four
    · exact Scaled.phase_size hp hS
  have he := pow_le_pow_right₀ hp.one (by decide : 54 ≤ 65)
  have hc : 262272 ≤ L^2 := by nlinarith [hp.large]
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^65)]

theorem scaled_motion [NeZero d] (hj : 1 ≤ J) (hw : J ≤ L^5) :
    MotionBound G p T H U (2*J*√p) (radius p J R) := by
  have ht := Scaled.inner_pos hp hS
  have hl := hp.pos
  have hu := hS.major
  have h := zero_lt_one.trans_le hj
  refine ⟨Scaled.travel hp hS h,le_trans ?_ hp.saving_lower⟩
  rw [change_eq hp.prime_pos ht,div_le_div_iff₀ ht (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scaled_cost hp hS h hw) (by positivity)) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (Scaled.displacement hp hS)

end
end
end Collisions.Axes
