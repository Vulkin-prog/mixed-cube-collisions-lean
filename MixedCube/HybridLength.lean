module

public import MixedCube.SingleLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A second moment on any family satisfying the local sieve -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}


theorem sample_grid (hi : Block I L) (hl : 0 < L)
    (hp : LocalSieve P Frequency.value D) (hj : 0 < J)
    (c : ℕ → ℂ) (t : ℝ) :
    (∑ j ∈ heights J, ∑ f ∈ P, ‖Model.transform I c f (-(t+j/128))‖^2) ≤
      hybridConstant * (J*D+2*L) * ∑ i ∈ I, ‖c i‖^2 := by
  have h := block_grid hi hl hp hj (fun i => c i * additive (t*log i))
  rw [sum_product] at h
  simp only [norm_mul,additive_norm,mul_one] at h
  simpa only [transform_grid hi hl] using h

theorem family_energy (hi : Block I L) (hl : 0 < L)
    (hp : LocalSieve P Frequency.value D) (ht : 0 ≤ T) (hj : 0 < J)
    (hw : 128*T ≤ J) (c : ℕ → ℂ) :
    (∑ f ∈ P, energy I c f T) ≤
      (hybridConstant * (J*D+2*L) * ∑ i ∈ I, ‖c i‖^2)/128 := by
  have hc (f : Frequency) := (transform_continuous I c f).norm.pow 2
  have hg : Continuous (fun t => ∑ f ∈ P, ‖Model.transform I c f t‖^2) :=
    continuous_finsetSum _ (fun f _ => hc f)
  have he := negative_grid hg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    ht hw (sample_grid hi hl hp hj c)
  rw [integral_finsetSum] at he
  · exact he
  exact fun f _ => (hc f).integrableOn_Icc

def gridCost := 256 * hybridConstant

theorem grid_pos : 0 < gridCost := mul_pos (by norm_num) hybridConstant_pos

theorem family_bound (hl : 0 < L) (hp : LocalSieve P Frequency.value D)
    (ht : 1 ≤ T) (hL : D*T ≤ 100*L) (hc : ∀ i ∈ slab L, ‖c i‖ ≤ 1) :
    (∑ f ∈ P, energy (slab L) (ratio c) f T) ≤ gridCost := by
  have ht' := zero_lt_one.trans_le ht
  have hh := hybridConstant_pos
  let J := ⌈128*T⌉₊
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hb : (J:ℝ) ≤ 129*T := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 128*T by positivity)
    dsimp [J]
    linarith
  refine (family_energy (slab_block hl.le) hl hp ht'.le hj (Nat.le_ceil _) (ratio c)).trans ?_
  have h : (J:ℝ)*D+2*L ≤ 16384*L := by
    linarith [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hp.one)]
  have := hp.one
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h hh.le)
    (ratio_energy hl zero_le_one hc) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 128)).trans_eq ?_
  unfold gridCost
  field_simp
  ring

end
end
end Collisions.Mass
