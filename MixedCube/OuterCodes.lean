module

public import MixedCube.MinorCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The outer modulus, three prime labels and the divisors of their difference -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

variable {b₁ b₂ b₃ : Base} {F F₁ F₂ F₃ F₄ : Finset Base} {w₁ w₂ : Summand}
    {U₁ U₂ : Finset Summand}

theorem ways_nat (f : ι → ℕ) (hu : 1 ≤ U) (hf : ∀ i ∈ S, (f i:ℝ) ≤ U) :
    Ways S f (3*U) := by
  have hh := ways_abs (S := S) (fun i => (f i:ℤ)) hu (fun i hm => by simpa using hf i hm)
  rw [Ways,← card_image_of_injective _ (Int.ofNat_injective),image_image]
  exact hh

def codeCount (K L B₀ : ℝ) := 3*(K*B₀)*(3*(K*L)*(3*(K*L)*(3*(K*L))))

theorem main_choices (hs : Bin K G L R J B₀)
    (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i) :
    Ways U₁ (fun i => i.data.main) (codeCount K L B₀) := by
  have ht := one_le_mul_of_one_le_of_one_le hs.const hs.primes
  have hu := ways_nat (S := U₁) (fun i => i.data.s)
    (one_le_mul_of_one_le_of_one_le hs.const hs.length) fun i hm => (hi _ hm).range.sSmall
  have he := ways_abs (S := U₁) (fun i => i.data.ell) ht fun i hm => (hi _ hm).range.boxed.middle
  have hl := ways_abs (S := U₁) (fun i => i.data.left.p) ht fun i hm => (hi _ hm).range.boxed.left
  have hr := ways_abs (S := U₁) (fun i => i.data.right.p) ht fun i hm => (hi _ hm).range.boxed.right
  exact hu.pair (he.pair (hl.pair hr))

theorem common_choices (hb : Budget Y T) (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i)
    (h₁ : Range Y K G L R J B₀ a b₁) (hm : ∀ i ∈ U₁, i.data.main = b₁.main) :
    Ways U₁ (fun i => i.data.common) T := by
  refine ways _ (hb.tau (b₁.left.p-b₁.right.p).natAbs (by simpa using h₁.gap)) ?_
  intro i hi'
  refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ?_,
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr h₁.diff)⟩
  have hh := hm i hi'
  simp only [Base.main,Prod.mk.injEq] at hh
  rw [← hh.2.2.1,← hh.2.2.2]
  exact (hi i hi').range.hdiv

theorem finite_count (hs : Bin K G L R J B₀) (hb : Budget Y T)
    (hi : ∀ i ∈ U₁, Member Y K G L R J B₀ a i) :
    (U₁.card:ℝ) ≤ 642453120*K^11*T^2*B₀^2*L^3*(J/L)^4*(1+J/R) := by
  have ht := hb.pos
  have hu := zero_lt_one.trans_le hs.length
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.toScales.positive
  have hpos : 0 ≤ mainCost K L R J B₀ T := by unfold mainCost;positivity
  refine le_trans (by_fibres (main_choices hs hi) (mul_nonneg ht.le hpos) ?_) ?_
  · intro j hj S hS he
    have hc := common_choices hb (fun i hx => hi i (hS hx)) (hi j hj).range he
    refine by_fibres hc hpos ?_
    intro k hk W hw he'
    exact count_common hs hb (fun i hx => hi i (hS (hw hx))) (hi k (hS hk)).range
      (fun i hx => (he i (hw hx)).trans (he k hk).symm) he'
  · unfold codeCount mainCost
    exact le_of_eq (by ring)

end
end
end Collisions.Second
