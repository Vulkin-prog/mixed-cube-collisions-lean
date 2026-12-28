module

public import MixedCube.LevelSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A discrete trace inequality for a matrix of Fourier samples -/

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

variable {u₀ : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}


theorem row_product (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hf : ∑ i ∈ I, ‖f i‖^2 ≤ C*A^2) (hg : ∑ i ∈ I, ‖g i‖^2 ≤ C*H^2) :
    (∑ i ∈ I, ‖f i‖*‖g i‖) ≤ C*A*H := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq I (fun i => ‖f i‖) (fun i => ‖g i‖)).trans
    ((mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

theorem square_change (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hf : ∑ i ∈ I, ‖f i‖^2 ≤ C*A^2) (hg : ∑ i ∈ I, ‖g i‖^2 ≤ C*A^2)
    (hd : ∑ i ∈ I, ‖g i-f i‖^2 ≤ C*H^2) :
    (∑ i ∈ I, |‖g i‖^2-‖f i‖^2|) ≤ 2*C*A*H := by
  refine le_trans (sum_le_sum (g := fun i =>
    ‖g i‖*‖g i-f i‖ + ‖f i‖*‖g i-f i‖) ?_) ?_
  · intro i _
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖g i‖+‖f i‖),← add_mul]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)
  rw [sum_add_distrib]
  exact (add_le_add (row_product (g := fun i => g i-f i) hc ha hh hg hd)
    (row_product (g := fun i => g i-f i) hc ha hh hf hd)).trans_eq (by ring)

def changes (V : ℝ) := (slab V).filter fun j => j+1 ∈ slab V

theorem top_slab (hv : 1 ≤ V) : ⌊2*V⌋₊ ∈ slab V := by
  have hp := zero_lt_one.trans_le hv
  rw [mem_slab hp.le]
  exact ⟨by linarith [Nat.lt_floor_add_one (2*V)],Nat.floor_le (by positivity)⟩

theorem trace_slab (V : ℝ) (f : ℕ → ℝ) (hj : j ∈ slab V) :
    f j ≤ f ⌊2*V⌋₊ + ∑ i ∈ changes V, |f (i+1)-f i| := by
  have he : Ico j ⌊2*V⌋₊ ⊆ changes V := by
    intro i hi
    simp only [changes,mem_filter,slab,mem_Ioc,mem_Ico] at *
    omega
  have hh := (abs_sum_le_sum_abs (fun i => f (i+1)-f i) _).trans
    (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => abs_nonneg _))
  rw [sum_Ico_sub f (mem_Ioc.mp hj).2] at hh
  linarith [(abs_le.mp hh).1]

end
end
end Collisions.Arc
