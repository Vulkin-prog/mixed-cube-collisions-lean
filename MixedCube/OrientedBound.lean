module

public import MixedCube.OrientedForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Summing the separated estimates at all levels -/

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


theorem mixed_sum (P : α → ι → ZMod p) (o : ι → ℕ) (U₀ : ℕ → ZMod p → ℂ) (R : ℕ) :
    mixed P o (fun _ z => ∑ i ∈ Icc 1 R, U₀ i z) =
    ∑ x : ι → Index R, mixed P o (fun i => U₀ (x i)) := by
  have he (z : ZMod p) : ∑ i ∈ Icc 1 R, U₀ i z = ∑ i : Index R, U₀ i z :=
    (sum_coe_sort _ (fun i => U₀ i z)).symm
  simp only [mixed,form,amplitudeAt,orient,he,map_sum,Fintype.prod_sum,expect_sum_comm]

theorem mixed_levels [NeZero p] (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D)
    (hD : 1 ≤ D) (hc : Fintype.card ι = 2*m) (hn : ∀ i ∈ Icc 1 R, 0 ≤ price₀ i)
    (ha : ∑ i ∈ Icc 1 R, price₀ i^m ≤ M) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hu : ∀ k ∈ Icc 1 R, Mixture (atomSet k) (price₀ k) (U₀ k))
    (hf : ∀ k : ι → ℕ, (∀ i, k i ∈ Icc 1 R) → ∀ V, (∀ i, V i ∈ atomSet (k i)) →
      ‖mixed P orientation V‖ ≤ (if Repeated m k then C else 0)+E) :
    ‖mixed P orientation (fun _ z => ∑ k ∈ Icc 1 R, U₀ k z)‖ ≤
      C*(D^(2^(2*m))*M)^2 + E*(∑ k ∈ Icc 1 R, price₀ k)^(2*m) := by
  rw [mixed_sum]
  refine with_error hr hm hd hD hc hn ha hC (fun x => ?_)
  have hc' : 0 ≤ (if Repeated m (Layers.row x) then C else 0)+E :=
    add_nonneg (by split <;> first | assumption | exact le_rfl) hE
  have he := mixed_transfer (atoms := fun i => atomSet (Layers.row x i))
    (price := fun i => price₀ (Layers.row x i)) (U := fun i => U₀ (x i))
    hc' (fun i => hn _ (row_mem x i)) (hf (Layers.row x) (row_mem x))
    (S := univ) (fun i _ => hu _ (row_mem x i)) (fun i hi => (hi (mem_univ i)).elim)
  refine he.trans_eq ?_
  unfold Layers.row
  split <;> ring

end
end
end Collisions.Separate
