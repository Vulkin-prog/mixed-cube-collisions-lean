module

public import MixedCube.PairEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Testing the masses against arbitrary nonnegative conductor weights -/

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

variable {τ Λ : ℕ → ℝ}


def controlled (U : ℝ) (r R : ℕ) (τ Λ : ℕ → ℝ) :=
  ∀ d ∈ Icc 1 r, ∀ c : ℕ → ℂ, (∀ i ∈ slab (U/d), ‖c i‖ ≤ 1) →
    ∑ k ∈ Icc 1 R, Λ k ^ 2 * ∑ f ∈ group k, single U d c f (τ k) ≤ gridCost

def full (_ : ℕ) : ℝ := 1

theorem pair_dual (U V T K : ℝ) (d g : ℕ) (c e : ℕ → ℂ) (k : ℕ) :
    2*K*pairNorm U V d g c e (group k) T ≤
      K^2*(∑ f ∈ group k, single U d c f T) +
        (full k)^2 * ∑ f ∈ group k, single V g e f T := by
  simp only [pairNorm,mul_sum,← sum_add_distrib,full,one_pow,one_mul]
  refine sum_le_sum fun f _ => ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos grid_pos)
  convert weighted_pair U V T (K*gridCost) d g c e f using 1 <;> ring

theorem pair_total (hl : controlled U r R τ Λ) (hr : controlled V r R τ full)
    (hd : d ∈ Icc 1 r) (hg : g ∈ Icc 1 r)
    (hc : ∀ i ∈ slab (U/d), ‖c i‖ ≤ 1) (he : ∀ i ∈ slab (V/g), ‖e i‖ ≤ 1) :
    ∑ k ∈ Icc 1 R, Λ k*pairNorm U V d g c e (group k) (τ k) ≤ gridCost := by
  have hh := sum_le_sum (s := Icc 1 R) fun k _ => pair_dual U V (τ k) (Λ k) d g c e k
  simp only [mul_assoc (2:ℝ),← mul_sum,sum_add_distrib] at hh
  have h := hh.trans (add_le_add (hl _ hd c hc) (hr _ hg e he))
  linarith

theorem full_control (hu : 0 < U) (hR : 0 < R)
    (ht : 1 ≤ T) (hL : (R:ℝ)^2*T*r ≤ 100*U)
    (hh : ∀ k ∈ Icc 1 R, τ k ≤ T) :
    controlled U r R τ full := by
  intro d hd c hc
  obtain ⟨hl,hd⟩ := mem_Icc.mp hd
  have hp : (0:ℝ) < d := by exact_mod_cast hl
  have hn := zero_lt_one.trans_le ht
  have h : (R:ℝ)^2*T ≤ 100*(U/d) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)).trans hL
  refine le_trans (sum_le_sum (fun k hk => ?_)) (all_levels hl hu hR ht h hc)
  simp only [full,one_pow,one_mul]
  exact sum_le_sum fun f _ => single_mono _ _ _ _ (hh k hk)

end
end
end Collisions.Mass
