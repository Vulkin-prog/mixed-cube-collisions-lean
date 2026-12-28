module

public import MixedCube.RationalHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting the small-height classes without multiplicities -/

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

def rat (a : ℤ) (b q : ℕ) := ((b:ZMod q)⁻¹ * a).val

theorem Represents.value (h : Represents q c a b₀) : rat a b₀ q = c % q := by
  rw [rat,← h.2,← mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr h.1),
    one_mul,ZMod.val_natCast]

def param (q : ℕ) (u : ℕ × ℤ × ℕ × ℕ) :=
  rat u.2.1 u.2.2.1 (q/u.1) + (q/u.1)*u.2.2.2

theorem classes_cover (hu : 1 ≤ U) :
    Classes q U ⊆ (q.divisors ×ˢ signed U ×ˢ upto U ×ˢ range ⌊U⌋₊).image (param q) := by
  intro c hc
  obtain ⟨hl,_,e,a,b,hd,_,he,⟨_,ha,hb,hb'⟩,hr⟩ := mem_classes.mp hc
  have ht : c/(q/e) < e := Nat.div_lt_of_lt_mul (by rwa [Nat.div_mul_cancel hd])
  refine mem_image.mpr ⟨(e,a,b,c/(q/e)),?_,?_⟩
  · rw [mem_product,mem_product,mem_product,mem_range]
    exact ⟨Nat.mem_divisors.mpr ⟨hd,(Nat.zero_lt_of_lt hl).ne'⟩,signed_mem ha,
      (FreeNumerator.mem_upto (zero_le_one.trans hu)).mpr ⟨hb,hb'⟩,ht.trans_le (Nat.le_floor he)⟩
  · change rat a b (q/e) + (q/e)*(c/(q/e)) = c
    rw [hr.value,Nat.mod_add_div]

theorem classes_card (hu : 1 ≤ U) : ((Classes q U).card:ℝ) ≤ 3*tau q*U^3 := by
  have hb := zero_le_one.trans hu
  have he := (card_le_card (classes_cover (q:=q) hu)).trans card_image_le
  rw [card_product,card_product,card_product,card_range] at he
  refine (Nat.cast_le (α:=ℝ) |>.mpr he).trans ?_
  push_cast
  calc
    _ ≤ (q.divisors.card:ℝ)*(3*U*(U*U)) := by gcongr; exact signed_card hu; exact upto_card hb; exact Nat.floor_le hb
    _ = _ := by unfold tau;ring

end
end
end Collisions.Progressions
