module

public import MixedCube.OrientedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Multilinear transfer for mixtures without iterated integrals -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {P : α → ι → ZMod p} {Q : β → ι → ZMod q} {e : Equiv.Perm α}
    {U : ι → ZMod p → ℂ} {V : ι → ZMod q → ℂ} {ν : ι → ZMod q}
    {s : ι → ℕ} {u₀ : ℕ → ℝ}

variable {E₀ : Set (ZMod p → ℂ)} {atoms : ι → Set (ZMod p → ℂ)} {price : ι → ℝ}
    {z : α → ZMod p} {orientation : ι → ℕ}
    {U₀ : ℕ → ZMod p → ℂ} {atomSet : ℕ → Set (ZMod p → ℂ)}
    {price₀ : ℕ → ℝ}

variable [Fintype ι] [Fintype α]


def orient (orientation : ι → ℕ) (U : ι → ZMod p → ℂ) (i : ι) (x : ZMod p) :=
  conjugationPower (orientation i) (U i x)

def mixed (P : α → ι → ZMod p) (orientation : ι → ℕ) (U : ι → ZMod p → ℂ) :=
  form P (orient orientation U)

def without (P : α → ι → ZMod p) (orientation : ι → ℕ)
    (U : ι → ZMod p → ℂ) (i : ι) (a : α) :=
  ∏ j ∈ univ.erase i, orient orientation U j (P a j)

theorem mixed_replace (P : α → ι → ZMod p) (orientation : ι → ℕ) (U : ι → ZMod p → ℂ)
    (i : ι) (F : ZMod p → ℂ) :
    mixed P orientation (Function.update U i F) =
      𝔼 b, conjugationPower (orientation i) (F (P b i))*without P orientation U i b := by
  refine expect_congr rfl fun b _ => ?_
  unfold amplitudeAt
  rw [← mul_prod_erase _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
  · simp [orient]
  simp only [orient,Function.update_of_ne (mem_erase.mp hj).1]

variable [NeZero p]

theorem mixed_one {i : ι} (hf : Mixture E₀ M (U i)) (hB : 0 ≤ B)
    (he : ∀ F ∈ E₀, ‖mixed P orientation (Function.update U i F)‖ ≤ B) :
    ‖mixed P orientation U‖ ≤ M*B := by
  have hh := test_bound hf (fun a => P a i) (without P orientation U i) (orientation i) hB
    (fun f h => by rw [← mixed_replace];exact he f h)
  rw [← mixed_replace,Function.update_eq_self] at hh
  exact hh

theorem mixed_transfer (hB : 0 ≤ B) (hp : ∀ i, 0 ≤ price i)
    (he : ∀ V, (∀ i, V i ∈ atoms i) → ‖mixed P orientation V‖ ≤ B)
    (hm : ∀ i ∈ S, Mixture (atoms i) (price i) (U i))
    (hf : ∀ i ∉ S, U i ∈ atoms i) :
    ‖mixed P orientation U‖ ≤ (∏ i ∈ S, price i)*B := by
  induction S using Finset.induction_on generalizing U with
  | empty => simpa only [prod_empty,one_mul] using he U (fun i => hf i (notMem_empty _))
  | @insert i T hi ih =>
    rw [prod_insert hi,mul_assoc]
    refine mixed_one (hm i (mem_insert_self ..)) (mul_nonneg (prod_nonneg fun j _ => hp j) hB)
      (fun f hu => ih ?_ ?_)
    · intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
      exact hm _ (mem_insert_of_mem hj)
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact hu
    rw [Function.update_of_ne h]
    exact hf j (by simp [h,hj])

end
end
end Collisions.Separate
