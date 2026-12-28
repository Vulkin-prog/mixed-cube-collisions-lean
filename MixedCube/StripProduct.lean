module

public import MixedCube.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Grouping independent coefficients with only one divisor loss at each node -/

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


def mult (z : ℕ × ℕ) := z.1*z.2

def fibers (I J : Finset ℕ) (n : ℕ) := (I ×ˢ J).filter (fun z => mult z = n)

def joined (I J : Finset ℕ) (u v : ℕ → ℂ) (n : ℕ) :=
  ∑ z ∈ fibers I J n, u z.1 * v z.2

theorem joined_eq (I J : Finset ℕ) (u v : ℕ → ℂ) :
    combine (onSet I u) (onSet J v) =
      onSet ((I ×ˢ J).image mult) (joined I J u v) := by
  ext g
  simp only [combine_apply,onSet_apply,mul_sum,← mul_assoc]
  rw [← sum_product']
  rw [← sum_fiberwise_of_maps_to (t:=(I ×ˢ J).image mult) (g:=mult)
    (fun _ hz => mem_image_of_mem _ hz)]
  refine sum_congr rfl fun n _ => ?_
  rw [joined,sum_mul]
  exact sum_congr rfl fun z hz => by rw [show z.1*z.2 = n from (mem_filter.mp hz).2]

theorem fibers_card (hn : 0 < n) (I J : Finset ℕ) : (fibers I J n).card ≤ n.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2,(mem_filter.mp hz).2.symm⟩,hn.ne'⟩
  rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ he
  change a = c at he
  subst c
  have ha : a*b = n := (mem_filter.mp h₁).2
  have hb : a*d = n := (mem_filter.mp h₂).2
  have hp := Nat.pos_of_dvd_of_pos (show a ∣ n from ⟨b,ha.symm⟩) hn
  rw [Nat.eq_of_mul_eq_mul_left hp (ha.trans hb.symm)]

theorem joined_le (hn : 0 < n) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ A) (hv : ∀ i ∈ J, ‖v i‖ ≤ B) :
    ‖joined I J u v n‖ ≤ tau n*(A*B) := by
  refine (norm_sum_le ..).trans ?_
  have h (z : ℕ × ℕ) (hz : z ∈ fibers I J n) : ‖u z.1*v z.2‖ ≤ A*B := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    rw [norm_mul]
    exact mul_le_mul (hu _ hi) (hv _ hj) (norm_nonneg _) ha
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fibers_card hn I J)) (by positivity)

theorem Strip.mul (h₁ : Strip P M N A) (h₂ : Strip P' U V B)
    (hm : 0 ≤ M) (hu : 0 ≤ U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : ∀ n : ℕ, (n:ℝ) ≤ N*V → tau n ≤ Z) :
    Strip (combine P P') (M*U) (N*V) (Z*(A*B)) := by
  obtain ⟨I,u,rfl,h₁⟩ := h₁
  obtain ⟨J,v,rfl,h₂⟩ := h₂
  refine ⟨_,_,joined_eq I J u v,fun i hi => ?_⟩
  obtain ⟨⟨m,n⟩,he,rfl⟩ := mem_image.mp hi
  obtain ⟨hi,hj⟩ := mem_product.mp he
  obtain ⟨hp,hl,hr,_⟩ := h₁ _ hi
  obtain ⟨hp',hl',hr',_⟩ := h₂ _ hj
  have hm' : (↑(mult (m,n)):ℝ) ≤ N*V := by
    rw [mult,Nat.cast_mul]
    exact mul_le_mul hr hr' (by positivity) (hm.trans (hl.trans hr))
  refine ⟨Nat.mul_pos hp hp',?_,hm',?_⟩
  · rw [mult,Nat.cast_mul]
    exact mul_le_mul hl hl' hu (by positivity)
  exact (joined_le (Nat.mul_pos hp hp') ha hb (fun _ hi => (h₁ _ hi).2.2.2)
    (fun _ hj => (h₂ _ hj).2.2.2)).trans (mul_le_mul_of_nonneg_right (hz _ hm') (by positivity))

end
end
end Collisions.Progressions
