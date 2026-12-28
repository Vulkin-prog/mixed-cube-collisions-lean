module

public import MixedCube.SmallModuli
public import MixedCube.StripDyads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Moving any fraction before accounting for its denominator -/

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

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)


def fee (P : Test) (Q W D : ℝ) := ∑ q ∈ box Q, charge P (window W D) q

theorem fee_nn (P : Test) (Q W D : ℝ) : 0 ≤ fee P Q W D :=
  sum_nonneg fun _ _ => charge_nn ..

theorem fraction_exists [NeZero q] (ha : IsCoprime (q:ℤ) a) (hb : b₀.Coprime q) :
    ∃ c : ℕ, c.Coprime q ∧ Represents q c a b₀ := by
  let t := (b₀:ZMod q)⁻¹ * a
  have hh := FreeNumerator.unit_nat hb
  refine ⟨t.val,?_,hb,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact (FreeNumerator.unit_inv hh).mul ((ZMod.isUnit_intCast_iff_isCoprime ..).mpr ha)
  unfold t
  rw [ZMod.natCast_zmod_val,← mul_assoc,mul_comm (b₀:ZMod q),
    ZMod.inv_mul_of_unit _ hh,one_mul]

theorem common_move (P : Test) (h : W ≤ D) (a : ℤ) (b : ℕ) (Q : ℝ) :
    ∑ q ∈ box Q, common P a b W q ≤ ∑ q ∈ box Q, common P a b D q + fee P Q W D := by
  rw [fee,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  by_cases hh : IsCoprime (q:ℤ) a ∧ b.Coprime q
  · have : NeZero q := ⟨(in_box hq).ne'⟩
    obtain ⟨c,hc,he⟩ := fraction_exists hh.1 hh.2
    rw [← error_common hc he,← error_common hc he]
    exact error_change hc h _
  simp only [common,ite_eq_right hh,zero_add]
  exact charge_nn ..

theorem fee_sum (B : ι → Test) (s : Finset ι) (Q W D : ℝ) :
    fee (∑ i ∈ s, B i) Q W D ≤ ∑ i ∈ s, fee (B i) Q W D := by
  unfold fee
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  simp only [charge,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  conv_rhs => rw [sum_comm]
  simp only [readChar,LinearMap.sum_apply]
  exact sum_le_sum fun _ _ => norm_sum_le ..

theorem fee_total {B' : ι → Test} (h : ∀ i ∈ s, fee (B' i) Q W D ≤ A) :
    fee (∑ i ∈ s, B' i) Q W D ≤ s.card*A := by
  refine (fee_sum ..).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem price_from_fee (P : Test) (U W : ℝ) (hp : 0 ≤ Q) :
    cost P U W Q ≤ fee P Q W (2*Q) := by
  refine sum_le_sum fun q hq => part_le (charge_nn ..) fun c hc => ?_
  have : NeZero q := ⟨(in_box hq).ne'⟩
  exact error_top (mem_classes.mp hc).2.1 ((inside hp).mp hq).2 W P

end
end
end Collisions.Progressions
