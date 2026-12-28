module

public import MixedCube.MajorKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A separate Mellin length at each exact denominator -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


def length (B : ℝ) (k : ℕ) := 100*B/k

def model (Y : Series ι) (R : ℕ) (X : ℝ) (L : ℕ → ℝ) (W Ψ : ℝ → ℂ) (z : ℕ) :=
  Ψ (z/X) * ∑ i ∈ Y.support, Y.amount i / (Y.place i:ℂ) *
    ∑ k ∈ Icc 1 R, ramanujan k z (Y.place i) *
      arch (L k) W (log z - log (Y.place i))

def auxiliary (p : ℕ) (X B U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  model (input U V a b) ⌊B⌋₊ X (length B) W Ψ z.val

def original (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  smooth (input U V a b) ⌊Z⌋₊ X (100*Z) W Ψ z.val

theorem model_eq (Y : Series ι) (R : ℕ) (X T : ℝ) (W Ψ : ℝ → ℂ) :
    model Y R X (fun _ => T) W Ψ = smooth Y R X T W Ψ := by
  funext z
  simp only [model,smooth,Model.kernel,← sum_mul,mul_assoc]

theorem weighted_ramanujan (R z w : ℕ) (c : ℕ → ℂ) :
    (∑ k ∈ Icc 1 R, ramanujan k z w*c k) =
    ∑ s ∈ fractions R, additive (rationalPoint s * (z-w:ℝ))*c s.1 := by
  rw [fractions,sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  let : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  rw [ramanujan,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have he (n : ℕ) : FreeNumerator.ch q ((n*i:ℕ):ZMod q) =
      additive (((i:ℝ)/q)*n) := by
    rw [FreeNumerator.ch_std,← Int.cast_natCast,additive_iff_char]
    push_cast
    congr 1
    ring
  rw [he,he,rationalPoint,mul_sub]
  exact congrArg (· * c q) (FreeNumerator.phase_sub _ _).symm

def band (B : ℝ) (X A C : ℝ) (w₀ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) :=
  ∀ k ∈ Icc 1 ⌊B⌋₊, Parameters X (length B k) A C (𝓕 w₀) Ψ

def term (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X B : ℝ) (Y : Series ι) (ξ : ℝ)
    (s : RationalPoint) := responseAt g Ψ X (length B s.1) Y ξ s

end
end
end Collisions.Arc
