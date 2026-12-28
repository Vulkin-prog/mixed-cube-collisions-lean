module

public import MixedCube.TestGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counts for a whole minor and at one common test point -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

variable (hs : Scales K G L R J) (hb : Budget Y T) (hd : d ≠ 0) (hh : |(d:ℝ)| ≤ Y^20)
    (hi : ∀ i ∈ I, Boxed K G L R J d i)
include hs hb hd hh hi

theorem charge (ht : Costs E I) (hn : 0 ≤ E) (hv : 0 ≤ V)
    (h : ∀ j ∈ I, ∀ I₁ ⊆ I, j ∈ I₁ → (∀ i ∈ I₁, i.common = j.common) →
      Ways I₁ Pattern.ratios (V/j.common)) :
    (I.card:ℝ) ≤ T*(V*priceAt K G R J E) := by
  obtain ⟨hk,hg,_,hu,hj⟩ := hs.positive
  have hp : 0 ≤ priceAt K G R J E := by unfold priceAt;positivity
  have hc := common_cost hb hd hh hi
  refine by_fibres hc (by positivity) ?_
  intro j hj S hs' he
  let U := insert j S
  have hm : U ⊆ I := insert_subset hj hs'
  have hu' : Ways S Pattern.ratios (V/j.common) := by
    refine ways _ (h j hj U hm (mem_insert_self ..) ?_) fun i h₁ =>
      mem_image_of_mem _ (mem_insert_of_mem h₁)
    intro i hi
    rcases mem_insert.mp hi with rfl|h₂
    · rfl
    exact he i h₂
  have hpos := (hi _ hj).pos hs
  rw [show V*priceAt K G R J E = V/j.common*(j.common*priceAt K G R J E) by
    field_simp]
  refine by_fibres hu' (by positivity) ?_
  intro a ha W hw hh'
  rw [← he a ha]
  exact price_at hs hi ht hn (hs' ha) (Subset.trans hw hs') hh'

theorem all_bound :
    (I.card:ℝ) ≤ 78732*K^7*T*L^3*volume G R J := by
  have hp := one_le_mul_of_one_le_of_one_le hs.const hs.primes
  refine (charge hs hb hd hh hi (all_costs hp hi) (by linarith)
    (by positivity : 0 ≤ 36*R^2) (fun _ _ _ hm hj he =>
      grid_cost hs (fun i hx => hi i (hm hx)) hj he)).trans_eq ?_
  unfold priceAt volume
  ring

def testBound (K T G R J : ℝ) (c d : ℤ) :=
  22032*K^6*T^4*volume G R J*(1+J/R)*c/|(d:ℝ)|

theorem active_bound (hv : Visible X d) (hc : 0 < c) (hu : |(d:ℝ)| ≤ K*R*J/L)
    (hz : Probe Y (c • X)) (ht : ∀ i ∈ I, CompactRows Y i ∧ Active c d X i) :
    (I.card:ℝ) ≤ testBound K T G R J c d := by
  obtain ⟨hk,hg,_,hr,hj⟩ := hs.positive
  have hp := hb.pos
  have hw := tested_costs (I := I) hb hz (fun i hm => ⟨(ht i hm).1,(ht i hm).2.2⟩)
  refine (charge hs hb hd hh hi hw (by positivity)
    (by positivity : 0 ≤ 34*K^2*(1+J/R)*R^2*c/|(d:ℝ)|)
    (fun _ _ _ hm hj he => test_cost hs hd hu hv hc (fun i hx => hi i (hm hx))
      (fun i hx => (ht i (hm hx)).2) hj he)).trans_eq ?_
  unfold priceAt testBound volume
  ring

end
end
end Collisions.Column
