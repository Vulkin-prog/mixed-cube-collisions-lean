module

public import MixedCube.SeparatedAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Fourth counting norm over exact denominators for the cubic Gowers norm -/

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

variable [NeZero p] [NeZero q]


def cubeCost (p q : ℕ) [NeZero p] [NeZero q] (A : ℝ) (_ : ℕ)
    (F : ZMod p → ℂ) (G : ZMod q → ℂ) :=
  gowersNorm 3 F^8 * gowersNorm 3 G^8 ≤ A

theorem cube_product {U : Vertex → ZMod p → ℂ} {V : Vertex → ZMod q → ℂ}
    {s : Vertex → ℕ} (hA : 0 ≤ A) (hv : ∀ i, Pure B 1 (s i) (V i))
    (hf : ∀ i, cubeCost p q A (s i) (U i) (V i)) :
    ‖mixed (cornerAt p) booleanWeight U‖ * ‖mixed (cornerAt q) booleanWeight V‖ ≤
      if Repeated 4 s then A else 0 := by
  by_cases he : mixed (cornerAt q) booleanWeight V = 0
  · rw [he,norm_zero,mul_zero]
    split <;> first | assumption | exact le_rfl
  rw [ite_eq_left (corner_levels hv he)]
  unfold mixed orient
  rw [corner_form,corner_form]
  have h₁ := norm_mixedGowersMoment_le 2 U
  have h₂ := norm_mixedGowersMoment_le 2 V
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hA
  rw [mul_pow,← prod_pow,← prod_pow,← prod_mul_distrib]
  exact (prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (by positivity))
    (fun i _ => show _ ≤ A from hf i)).trans_eq (by simp [Vertex])

theorem mixed_eighth (F : ZMod p → ℂ) :
    ‖mixed (cornerAt p) booleanWeight (fun _ => F)‖ = gowersNorm 3 F^8 := by
  unfold mixed orient
  rw [corner_form,mixedGowersMoment_const,norm_gowersMoment]
  exact (gowersNorm_pow 2 F).symm

theorem cube_bound (h₁ : 1 ≤ B) (hx : B^6 ≤ X) (hn : 136 < X) (hpp : 20*X < p)
    (hC : 0 ≤ C) (hr : 1 ≤ R) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (hp : ∀ i ∈ Icc 1 R, 0 ≤ price₀ i)
    (ha : ∑ i ∈ Icc 1 R, price₀ i^4 ≤ M) (hA : 0 ≤ A)
    (hu : ∀ k ∈ Icc 1 R, Mixture (factors X B C 1 (cubeCost p q A) k) (price₀ k) (U₀ k)) :
    gowersNorm 3 (fun z => ∑ k ∈ Icc 1 R, U₀ k z)^8 ≤
      A*(D^256*M)^2 + loss C X 8*(∑ k ∈ Icc 1 R, price₀ k)^8 := by
  have hh : Fintype.card Vertex = 8 := by simp [Vertex]
  rw [← mixed_eighth]
  have he := separated_bound (cube_bridge (q := q) hpp (by linarith)) h₁ hx hn hC hh.le
    hr (by decide : 0 < 4) hd hD hh hp ha hA hu (orientation := booleanWeight)
    (fun _ _ _ _ hv hf => cube_product hA hv hf)
  rw [hh] at he
  exact he

end
end
end Collisions.Separate
