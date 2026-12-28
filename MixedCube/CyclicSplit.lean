module

public import MixedCube.CommonModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A simultaneous model for both product dyads -/

namespace Collisions.Projection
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

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open FourierModel Central

theorem approximation_eventually (he : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, Approximation M (M^ε) := by
  have he' : 0 < ε/8 := by positivity
  obtain ⟨C,h⟩ := Mass.cost_eventually tests he'
  filter_upwards [h,Mass.first_eventually tests he',
    ModelBound.upper tests (by norm_num : (0:ℝ) < 2/15) he,eventually_ge_atTop (1:ℝ)]
    with M hc hs hu hm
  intro U V u v heq hl ho hu' hv'
  obtain ⟨p,hp,hl',hr⟩ := cycle_exists hm
  have : Fact p.Prime := ⟨hp⟩
  have ht : ModelBound.Room p M U V (2/15) := ⟨hm,by norm_num,hl,ho,heq,hl'.le,hr⟩
  have hU := zero_lt_one.trans_le ht.first
  have hV := hU.trans_le ho
  have hi : ModelBound.Inputs U V (liftSeq u) (liftSeq v) :=
    ⟨liftSeq_bound hU.le hu',liftSeq_bound hV.le hv'⟩
  have ha := ht.ranges hi
  have hC := hc p _ _ _ _ _ ha
  obtain ⟨hz,hb,hr₁,hr₂⟩ := depth hm
  obtain ⟨hw,hd,_⟩ := ht.small_cut hz hb
  obtain ⟨_,hg,hf⟩ := hu p _ _ _ ht hz hb _ _ hi
  rw [hr₁] at hg
  rw [hr₂] at hf
  let L := Mass.short p M (modelDepth M) U V (liftSeq u) (liftSeq v) apron
  let H := Insertion.convolution p U V (liftSeq u) (liftSeq v)
  have he₁ : (M^(ε/8))^8 = M^ε := by
    rw [← Real.rpow_mul_natCast ht.root_pos.le]
    norm_num
  have hL (x) : ‖L x‖ ≤ M^ε :=
    (Mass.short_point ha hC (hs p hl'.le) hz (Mass.low_le hz hw) hd x).trans_eq he₁
  have he₂ : 4*(U*V) < (p:ℝ) := by rw [heq];linarith
  refine ⟨p,inferInstance,H-L,L,hl'.le,hr,?_,?_,hg,hL,hf⟩
  · intro i hi'
    rw [← heq] at hi'
    rw [product_cycle hU hV he₂, sampled,sampled,Pi.sub_apply,sub_add_cancel]
    exact hi'
  intro i
  have hi₀ : ‖H i‖ ≤ M^ε := by
    have hh := Model.convolution_le hU hV he₂ zero_le_one hi.1 hi.2 i
    rw [one_pow,mul_one] at hh
    exact hh.trans ((hC.residue i).trans (Real.rpow_le_rpow_of_exponent_le hm (by linarith)))
  rw [Pi.sub_apply,two_mul]
  exact (norm_sub_le ..).trans (add_le_add hi₀ (hL i))

end
end
end Collisions.Projection
