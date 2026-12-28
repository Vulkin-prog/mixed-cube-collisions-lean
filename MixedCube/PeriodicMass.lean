module

public import MixedCube.CorrectedSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The periodic coefficient summed before the line count -/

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

def transform (B : Frame p) (ρ : Residue d) :=
  act (red d B.row₁,red d B.row₂) ρ

def coeff (G : Data d 4) (B : Frame p) (ρ : Residue d) :=
  ‖G.A (transform B ρ)‖

def mass [NeZero d] (G : Data d 4) := (∑ ρ, ‖G.A ρ‖)/(d:ℝ)^2

theorem transform_inj (B : Frame p) (hd : d.Coprime p) :
    Function.Injective (transform (d := d) B) := by
  let l := red d B.row₁
  let r := red d B.row₂
  have hc : IsUnit (det l r) := by
    rw [show det l r = (p:ZMod d) by
      unfold l r
      rw [red_det,B.det_rows,Int.cast_natCast]]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hd.symm
  intro i j h
  have h₁ : dot l i = dot l j := congrArg Prod.fst h
  have h₂ : dot r i = dot r j := congrArg Prod.snd h
  simp only [dot] at h₁ h₂
  refine Prod.ext (hc.mul_left_cancel ?_) (hc.mul_left_cancel ?_) <;> unfold det
  · linear_combination r.2*h₁ - l.2*h₂
  · linear_combination -r.1*h₁ + l.1*h₂

theorem coeff_nonneg (G : Data d 4) (B : Frame p) (ρ : Residue d) :
    0 ≤ coeff G B ρ := norm_nonneg _

theorem coeff_le (G : Data d 4) (B : Frame p) (ρ : Residue d) :
    coeff G B ρ ≤ 1 := G.ha _

variable [NeZero d]

theorem mass_pos (G : Data d 4) : 0 ≤ mass G := by unfold mass;positivity

theorem periodic_norm (G : Data d 4) (b : ℤ) (B : Frame p) (ρ : Residue d) :
    ‖G.periodic b B ρ‖ = coeff G B ρ := by
  rw [Data.periodic,norm_mul,AddChar.norm_apply,mul_one]
  rfl

theorem coeff_sum (G : Data d 4) (s : Finset (Frame p)) (hd : d.Coprime p) :
    (∑ ρ, ∑ B ∈ s, coeff G B ρ) = s.card*((d:ℝ)^2*mass G) := by
  have he (B : Frame p) : (∑ ρ, coeff G B ρ) = ∑ ρ, ‖G.A ρ‖ :=
    Fintype.sum_bijective (transform B) (Finite.injective_iff_bijective.mp
      (transform_inj B hd)) _ _ (fun _ => rfl)
  rw [sum_comm]
  simp_rw [he]
  have hp := NeZero.pos d
  rw [sum_const,nsmul_eq_mul,mass,mul_div_cancel₀ _ (by positivity)]

end
end
end Collisions.Axes
