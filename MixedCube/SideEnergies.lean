module

public import MixedCube.HybridLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Two forms of the estimate after the divisor splitting -/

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


def single (U : ℝ) (d : ℕ) (c : ℕ → ℂ) (f : Frequency) (T : ℝ) :=
  energy (slab (U/d)) (ratio c) (inverseFrequency f) T

theorem single_nn (U : ℝ) (d : ℕ) (c : ℕ → ℂ) (f : Frequency) (T : ℝ) :
    0 ≤ single U d c f T := energy_nonneg ..

theorem single_mono (U : ℝ) (d : ℕ) (c : ℕ → ℂ) (f : Frequency) (h : T ≤ H) :
    single U d c f T ≤ single U d c f H := by
  exact setIntegral_mono_set ((transform_continuous ..).norm.pow 2 |>.integrableOn_Icc)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall
      (show Mellin.window T ⊆ Mellin.window H from Set.Icc_subset_Icc (neg_le_neg h) h))

theorem group_inverse (k : ℕ) (H : Frequency → ℝ) :
    ∑ f ∈ group k, H (inverseFrequency f) = ∑ f ∈ group k, H f := by
  have he (f : Frequency) : inverseFrequency (inverseFrequency f) = f := by
    obtain ⟨d,h,c,hc⟩ := f
    unfold inverseFrequency
    dsimp only
    congr 1
    exact inv_inv c
  have hm (f : Frequency) (hf : f ∈ group k) : inverseFrequency f ∈ group k :=
    mem_group.mpr ((mem_group (f := f)).mp hf)
  exact sum_nbij' inverseFrequency inverseFrequency hm hm (fun _ _ => he _) (fun _ _ => he _)
    (fun _ _ => rfl)

theorem one_level (hd : 0 < d) (hu : 0 < U) (hk : 0 < k)
    (ht : 1 ≤ T) (hL : (k:ℝ)*T ≤ 100*(U/d))
    (hc : ∀ i ∈ slab (U/d), ‖c i‖ ≤ 1) :
    ∑ f ∈ group k, single U d c f T ≤ gridCost := by
  unfold single
  rw [group_inverse k (fun f => energy (slab (U/d)) (ratio c) f T)]
  exact family_bound (by positivity) (single_local hk) ht hL hc

theorem all_levels (hd : 0 < d) (hu : 0 < U) (hr : 0 < R)
    (ht : 1 ≤ T) (hL : (R:ℝ)^2*T ≤ 100*(U/d))
    (hc : ∀ i ∈ slab (U/d), ‖c i‖ ≤ 1) :
    ∑ k ∈ Icc 1 R, ∑ f ∈ group k, single U d c f T ≤ gridCost := by
  rw [← sum_pool]
  unfold single
  rw [sum_inverse R (fun f => energy (slab (U/d)) (ratio c) f T)]
  exact family_bound (by positivity) (pool_local hr) ht hL hc

end
end
end Collisions.Mass
