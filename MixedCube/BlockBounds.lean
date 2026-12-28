module

public import MixedCube.Quad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Passing pointwise counting estimates to the averaged square -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}

def OnBlocks (a : ℤ) (N Z : ℝ) (E : Finset ι) (b₀ : ι → ℕ) (k : ℕ) :=
  ∀ i ∈ E, ∀ j ∈ range k, At a (b₀ i+j) N Z

theorem over_blocks {s : Finset κ} (f : κ → ℕ → ℂ) (hE : E.Nonempty)
    (ht : ∀ i ∈ E, ∀ j ∈ range k, ∑ z ∈ s, ‖f z (b₀ i+j)‖ ≤ B) :
    ∑ z ∈ s, ‖blocks E b₀ k (f z)‖ ≤ k * B := by
  have hc : 0 < (E.card:ℝ) := by exact_mod_cast hE.card_pos
  simp only [blocks_apply,block_apply,norm_mul,norm_inv,Complex.norm_natCast,← mul_sum]
  rw [inv_mul_le_iff₀ hc]
  refine (sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [sum_comm]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (fun j hj => ht i hi j hj)).trans_eq (by simp)

theorem Dyad.off_blocks (h : Dyad a I Q N W Z) (hE : E.Nonempty)
    (ht : OnBlocks a N Z E b₀ k) :
    ∑ z ∈ Marked.off I N W, ‖blocks E b₀ k (del a W z)‖ ≤
      k * (36 * Z^7 * N^2 / W) :=
  over_blocks (del a W) hE fun i hi j hj => h.off (ht i hi j hj)

theorem Dyad.detect_pair (h : Dyad a I Q N W Z) (hm : At a m N Z)
    (hu : u ∈ box N) (hv : v ∈ box N) :
    ∑ z ∈ I ×ˢ I, ‖detect a (z,u,v) m‖ ≤ Z^2 := by
  rw [sum_product]
  change ∑ q ∈ I, ∑ d ∈ I, ‖rawTest q (target a q) (u*m) * rawTest d (target a d) (v*m)‖ ≤ _
  simp only [norm_mul,← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul (hm.hits h.sub hu) (hm.hits h.sub hv)
    (sum_nonneg fun _ _ => ind_nonneg) h.zp.le

theorem Dyad.detect_blocks (h : Dyad a I Q N W Z) (hE : E.Nonempty)
    (ht : OnBlocks a N Z E b₀ k) (hu : u ∈ box N) (hv : v ∈ box N) :
    ∑ z ∈ I ×ˢ I, ‖blocks E b₀ k (detect a (z,u,v))‖ ≤ k * Z^2 :=
  over_blocks (fun z => detect a (z,u,v)) hE fun i hi j hj => h.detect_pair (ht i hi j hj) hu hv

end
end
end Collisions.Marked
