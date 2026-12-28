module

public import MixedCube.PureLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Transfer from independent periodic and smooth means to the sampled atoms -/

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

variable {L₀ : (ι → ZMod q) → Prop} {J : ℕ → (ZMod p → ℂ) → (ZMod q → ℂ) → Prop}


def factors (X B C : ℝ) (l : ℕ) [NeZero q]
    (J : ℕ → (ZMod p → ℂ) → (ZMod q → ℂ) → Prop) (k : ℕ) : Set (ZMod p → ℂ) :=
  {F | ∃ U V, Sample X C (slope X B) 68 U ∧ Pure B l k V ∧ J k U V ∧
    ∀ x : ZMod p, F x = U x * V x.val}

variable [Fintype ι] [NeZero p] [NeZero q]

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]


theorem atom_transfer (h : Bridge P Q X L₀) (h₁ : 1 ≤ B) (hx : B^6 ≤ X)
    (hn : 136 < X) (hC : 0 ≤ C) (hi : Fintype.card ι ≤ 8)
    (hf : ∀ i, U i ∈ factors X B C l J (s i))
    (he : ∀ U V, (∀ i, Sample X C (slope X B) 68 (U i)) →
      (∀ i, Pure B l (s i) (V i)) → (∀ i, J (s i) (U i) (V i)) →
      ‖mixed P orientation U‖ * ‖mixed Q orientation V‖ ≤ A) :
    ‖mixed P orientation U‖ ≤ A + loss C X (Fintype.card ι) := by
  choose F G hF hG hJ hU using hf
  have hh := h.bounded h₁ hx hn hC hi
    (fun i => (hF i).oriented (orientation i)) (fun i => ((hG i).oriented (orientation i)).toThin)
  have heq : orient orientation U = sample (orient orientation F) (orient orientation G) := by
    funext i x
    simp only [orient,hU,sample,map_mul]
  have hc : ‖mixed P orientation U - mixed P orientation F * mixed Q orientation G‖ ≤
      loss C X (Fintype.card ι) := by rw [mixed,heq];exact hh
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hc
    ((norm_mul ..).trans_le (he F G hF hG hJ)))

theorem separated_bound (h : Bridge P Q X L₀) (h₁ : 1 ≤ B) (hx : B^6 ≤ X)
    (hn : 136 < X) (hC : 0 ≤ C) (hi : Fintype.card ι ≤ 8)
    (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D)
    (hD : 1 ≤ D) (hc : Fintype.card ι = 2*m) (hp : ∀ i ∈ Icc 1 R, 0 ≤ price₀ i)
    (ha : ∑ i ∈ Icc 1 R, price₀ i^m ≤ M) (hA : 0 ≤ A)
    (hu : ∀ k ∈ Icc 1 R, Mixture (factors X B C l J k) (price₀ k) (U₀ k))
    (he : ∀ (s : ι → ℕ) U V, (∀ i, Sample X C (slope X B) 68 (U i)) →
      (∀ i, Pure B l (s i) (V i)) → (∀ i, J (s i) (U i) (V i)) →
      ‖mixed P orientation U‖ * ‖mixed Q orientation V‖ ≤
        if Repeated m s then A else 0) :
    ‖mixed P orientation (fun _ z => ∑ k ∈ Icc 1 R, U₀ k z)‖ ≤
      A*(D^(2^(2*m))*M)^2 + loss C X (Fintype.card ι)*(∑ k ∈ Icc 1 R, price₀ k)^(2*m) :=
  mixed_levels hr hm hd hD hc hp ha hA (loss_nn hC ..) hu
    (fun s _ _ hf => atom_transfer h h₁ hx hn hC hi hf (he s))

end
end
end Collisions.Separate
