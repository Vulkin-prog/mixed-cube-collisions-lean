module

public import MixedCube.PrimeSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Explicit costs of parallel and nonparallel frame pairs -/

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

def bandCost (p : ℕ) (R W J A : ℝ) :=
  R^2*(191102976*J^10/((p:ℝ)*gain p)+31104*W^2*gain p*A)

omit [NeZero d] in
theorem bandPrice {Z : ℝ} (hj : 1 ≤ J) (hz : Z ≤ 9*W^2*p/J^2) (ha : 0 ≤ A) :
    36*(radius p J R)^2*(331776*J^8/gain p+6*gain p*Z*A) ≤ bandCost p R W J A := by
  have hp := (Fact.out : p.Prime).pos
  have h := zero_lt_one.trans_le hj
  have hg := gain_pos p
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) ha))
    (by positivity)) (le_of_eq ?_)
  rw [radius,div_pow,sq_sqrt (Nat.cast_nonneg _),bandCost]
  field_simp
  ring

omit [NeZero d] in
theorem radius_period (hp : (d:ℝ)*p ≤ R) (hj : 1 ≤ J) :
    (d:ℝ) ≤ radius p J R := by
  have hu : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn := zero_lt_one.trans_le hu
  have he : √p ≤ (p:ℝ) := (Real.sqrt_le_left hn.le).mpr (le_self_pow₀ hu (by decide))
  rw [radius,le_div_iff₀ (by positivity)]
  have hr := (by positivity : 0 ≤ (d:ℝ)*p).trans hp
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
    (hp.trans (le_mul_of_one_le_left hr (by linarith)))

variable (hv : Valid G p U) (hΨ : Annular T R H Ψ)
include hv hΨ

theorem band_estimate (hR : (d:ℝ)*p ≤ R) (hj : 1 ≤ J) (hs : Frame.Band s G.l W J)
    (ht : MotionBound G p T H U (2*J*√p) (radius p J R)) :
    ‖∑ B ∈ s, ∑ y ∈ B.points (square R), summand G y*Ψ y‖ ≤ bandCost p R W J (mass G) := by
  obtain ⟨a,b,he⟩ := hv.coprime.isCoprime
  exact (band_mass hv hΨ he hj hs (radius_period hR hj) (radius_eq _ _).le ht).trans
    (bandPrice hj hs.card (mass_pos G))

end
end
end Collisions.Axes
