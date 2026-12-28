module

public import MixedCube.CoreCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Excluding short arguments with a large gcd or square part -/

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
open Progressions (Thin large_squares)

def clean (N W : ℝ) (p : ℕ × ℕ) :=
  p ∈ box N ×ˢ box N ∧ Thin W p.1 ∧ (p.1.gcd p.2:ℝ) ≤ W

def dirty (N W : ℝ) := (box N ×ˢ box N).filter (fun p => ¬ clean N W p)

theorem clean_ne (hp : clean N W s₀) (hw : W ≤ N) : s₀.1 ≠ s₀.2 := by
  obtain ⟨hl,_,hr⟩ := hp
  intro he
  rw [← he,Nat.gcd_self] at hr
  have hn := (mem_product.mp hl).1
  have hp := in_box hn
  exact (hr.trans hw).not_gt ((mem_box ((Nat.cast_nonneg _).trans (hr.trans hw))).mp hn).1

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.dirty_card : ((dirty N W).card:ℝ) ≤ 12 * Z * N^2 / W := by
  let L := (box N).filter fun u => ¬ Thin W u
  let R (u : ℕ) := (box N).filter fun v => W < (u.gcd v:ℝ)
  let T (u : ℕ) := (R u).image fun v => (u,v)
  have hc : dirty N W ⊆ (L ×ˢ box N) ∪ (box N).biUnion T := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_filter.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp hi
    by_cases hn : Thin W z.1
    · have he : W < (z.1.gcd z.2:ℝ) := lt_of_not_ge (fun hh => hj ⟨hi,hn,hh⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨z.1,hu,
        mem_image.mpr ⟨z.2,mem_filter.mpr ⟨hv,he⟩,rfl⟩⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hn⟩,hv⟩)
  have hn := h.np
  have hw := h.wp
  have hz := h.zp
  have hi := card_box hn.le
  have hj : (((box N).biUnion T).card:ℝ) ≤ (2*N)*(Z*(2*N)/W) := by
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (g:=fun _ => Z*(2*N)/W) ?_).trans ?_
    · intro u hu
      refine le_trans (Nat.cast_le.mpr card_image_le)
        ((big_card hn.le (in_box hu) (Subset.refl (box N)) hw).trans ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.tn _ hu)
        (by positivity)) hw.le
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hc).trans (card_union_le ..))) ?_
  rw [Nat.cast_add,card_product,Nat.cast_mul]
  refine (add_le_add (mul_le_mul (large_squares hn.le hw) hi (by positivity)
    (by positivity)) hj).trans ?_
  field_simp
  linarith [h.one]

theorem Dyad.dirty_cost (hE : E.Nonempty) (ht : OnBlocks a N Z E b₀ k) :
    ∑ z ∈ (I ×ˢ I) ×ˢ dirty N W, ‖core (blocks E b₀ k) a z‖ ≤ 60*k*Z^3*N^2/W := by
  rw [sum_product,sum_comm]
  have hz := h.zp
  refine (sum_le_sum (g:=fun _ => 5*k*Z^2) ?_).trans ?_
  · intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
    exact h.core_pair hE ht hu hv
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.dirty_card (by positivity)).trans_eq (by ring)

end
end
end Collisions.Marked
