module

public import MixedCube.UnitBound
public import MixedCube.VertexMod
public import MixedCube.CloudSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Factorisation of the path transform as a product of squares -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}

variable [NeZero d]


def states (d : ℕ) [NeZero d] (S : Finset ℤ) := S ×ˢ (univ : Finset (ZMod d)ˣ)

def point (D : ℕ) (c : ℤ) (g : ℤ → ℝ) (i : ℤ × (ZMod d)ˣ) :=
  g i.1 + (-(c:ℝ)*rep i.2⁻¹/((d:ℝ)*D))

def tag (D : ℕ) (i : ℤ × (ZMod d)ˣ) := (D:ℤ)*rep i.2 - i.1

def cost (d : ℕ) [NeZero d] (S : Finset ℤ) (g : ℤ → ℝ) (c : ℤ) (p D K : ℕ) :=
  cloud (states d S) (point D c g) (tag D) p (d*D) D K

def mode (d : ℕ) [NeZero d] (S : Finset ℤ) (g : ℤ → ℝ) (c : ℤ) (D u : ℕ) :=
  ∑ l ∈ range (d*D), vertex S g (d*D) l u * unitWave d D c l u

theorem mode_nonneg : 0 ≤ mode d S g c D u :=
  sum_nonneg fun _ _ => mul_nonneg vertex_pos (wave_pos ..)

theorem product_wave {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (F : ι → ℝ) (G : κ → ℝ) :
    wave (A ×ˢ B) (fun z => F z.1 + G z.2) = wave A F * wave B G := by
  simp only [wave,sum_product,phase_add,← sum_mul_sum,norm_mul,mul_pow]

theorem mode_eq (S : Finset ℤ) (g : ℤ → ℝ) (c : ℤ) (D u : ℕ) :
    amps (states d S) (point D c g) (tag D) (d*D) u = mode d S g c D u := by
  refine sum_congr rfl fun l _ => ?_
  unfold vertex unitWave states
  rw [← product_wave]
  congr 1
  funext a
  unfold point tag
  push_cast; ring

theorem cost_eq (hd : 0 < D) (S : Finset ℤ) (g : ℤ → ℝ) (c : ℤ) (p K : ℕ) :
    (((d*D:ℕ):ℝ))*cost d S g c p D K =
      ∑ u ∈ range p, (D:ℝ)*coeff p u*multiplicity D K u*mode d S g c D u := by
  simp_rw [cost,cloud_eq (mul_pos (NeZero.pos d) hd) hd,mode_eq]

end
end
end Collisions.Pairs
