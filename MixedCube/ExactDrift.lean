module

public import MixedCube.DriftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact real phase after the index-p change of variables -/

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

def ratioK (G : Data d 4) (p : ℕ) := ((G.k*G.D:ℤ):ℝ)/((d:ℝ)*p)
def correction (G : Data d 4) (B : Frame p) (x : Point) :=
  additive (ratioK G p * drift B x (B.apply x))

def summand (G : Data d 4) (x : Point) :=
  G.A (red d x) * liftPhase G.k d x x (G.w x) * factor G.l G.f x

theorem summand_le (G : Data d 4) (x : Point) :
    ‖summand G x‖ ≤ ‖G.A (red d x)‖ := by
  rw [summand,norm_mul,norm_mul,liftPhase,additive_norm,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (G.hf.factor_bound _ _)

variable [Fact p.Prime] [NeZero d]

omit [NeZero d] in
theorem delta_exact (G : Data d 4) (hx : primitive (b₁.apply x)) :
    b₁.delta (b₁.apply x) G.w x = (G.D:ℝ)/p * drift b₁ x (b₁.apply x) := by
  have hp := (Fact.out : p.Prime).pos
  have hu : 0 < (quad x:ℝ) := by exact_mod_cast dot_self_pos (b₁.primitive_of_apply hx)
  have hv : 0 < (quad (b₁.apply x):ℝ) := by exact_mod_cast dot_self_pos hx
  have he := b₁.offset_delta G.coherent hx (dot_self_pos hx).ne'
  rw [drift]
  field_simp
  simpa only [quad,mul_assoc,mul_left_comm,mul_comm] using he

theorem phase_exact (G : Data d 4) (he : a*d + b*p = (1:ℤ))
    (hx : primitive (b₁.apply x)) :
    liftPhase G.k d (b₁.apply x) (b₁.apply x) (G.w (b₁.apply x)) =
    correction G b₁ x * (common p d G.k G.w x *
      ZMod.stdAddChar (((G.k*b:ℤ):ZMod d) * b₁.periodicOffset d G.w (red d x)) *
      b₁.twist G.D G.w (G.k*a:ℤ) x) := by
  rw [← b₁.offset_split G.coherent hx he,correction,← additive_add,liftPhase,Int.cast_natCast]
  have h := delta_exact G hx
  unfold Frame.delta at h
  congr 1
  rw [ratioK,Int.cast_mul]
  rw [show (G.k:ℝ)*G.D / ((d:ℝ)*p) * drift b₁ x (b₁.apply x) =
    G.k/d * (G.D/p * drift b₁ x (b₁.apply x)) by ring, ← h]
  ring

theorem term_exact (G : Data d 4) (he : a*d + b*p = (1:ℤ))
    (hx : primitive (b₁.apply x)) :
    summand G (b₁.apply x) = common p d G.k G.w x * (G.main a b b₁ x*correction G b₁ x) := by
  rw [summand,phase_exact G he hx,Data.main,G.rows_factor,Data.periodic,b₁.red_apply]
  ring

end
end
end Collisions.Axes
