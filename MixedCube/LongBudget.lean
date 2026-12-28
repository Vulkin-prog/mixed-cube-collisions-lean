module

public import MixedCube.LongSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Explicit uniform parameters in the long-interval case of Section 14 -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

open FreeNumerator (envelope_nn at_product balancedProductMax delta)
open FreeNumerator.HB (Setup Match)
variable {γ : ℝ}

theorem free_pair_rescale (ha : 0 < A) (G : ℕ → ℂ) (N W : ℝ) (J : Finset ℕ) (q c : ℕ) :
    ‖error (freePair N G J) W q c‖ =
      A * ‖error (freePair N (fun n => ((A⁻¹:ℝ):ℂ)*G n) J) W q c‖ := by
  have hn : ‖(A:ℂ)‖ = A := by rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
  conv_rhs => lhs;rw [← hn]
  rw [← norm_mul]
  have he : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  congr 1
  simp only [error,freePair,combine_apply,onSet_apply,mul_sum,Complex.ofReal_inv]
  refine sum_congr rfl fun n _ => ?_
  refine sum_congr rfl fun m _ => ?_
  field_simp

theorem long_all (h : Setup x α θ γ η L) (hp : Match x α M N)
    (hq : 0 ≤ Q) (hX : 2*Q ≤ x^θ) (hj : Segment M J) (ha : 0 < A)
    (hg : Point N A G) (hw : 1 ≤ W) (hz : ∀ q ∈ box Q, tau q ≤ Z) :
    All (freePair N G J) Q W (Z^2*(2*A*(L^28*x^(1-γ)))) := by
  apply All.transfer _ hw hz
  have hn : 0 ≤ N := by linarith [hp.first]
  have hA : 0 < 2*A := by positivity
  have he : l2 (box N) G ≤ 2*A*√N := by
    refine le_of_sq_le_sq ((dyad_energy hn hg).trans ?_) (by positivity)
    rw [mul_pow,Real.sq_sqrt hn]
    nlinarith [mul_nonneg hn (sq_nonneg A)]
  have he' : l2 (box N) (fun n => (((2*A)⁻¹:ℝ):ℂ)*G n) ≤ √N := by
    rw [FreeNumerator.l2_smul _ _ (by positivity),inv_mul_le_iff₀ hA]
    exact he
  obtain ⟨E,hE,hb,h'⟩ := free_all h hp hq hX hj he'
  refine ⟨fun q => (2*A)*E q,fun _ hq => mul_nonneg hA.le (hE _ hq),?_,?_⟩
  · rw [← mul_sum];exact mul_le_mul_of_nonneg_left hb hA.le
  intro q hq c hc
  rw [free_pair_rescale hA]
  exact mul_le_mul_of_nonneg_left (h' _ hq _ hc) hA.le

theorem long_setup (hx : 64 ≤ x) (h : 4 ≤ x^(1/10000:ℝ)) (hl : FreeNumerator.Scale (x^320) L) :
    Setup x (494/1000) (501/1000) (1/1000) (1/10000) L := by
  refine ⟨hx,h,hl,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [FreeNumerator.HB.rate,FreeNumerator.HB.analyticRate]

end
end
end Collisions.Progressions
