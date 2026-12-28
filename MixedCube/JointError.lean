module

public import MixedCube.JointCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact conductor threshold after removing the lifting factor -/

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

theorem delta_crt [NeZero d] [NeZero m] (hd : d.Coprime m)
    (hc : c.Coprime (d*m)) (W : ℝ) (n : ℕ) :
    chiDelta W (d*m) c n = (d.totient:ℂ)⁻¹ *
      ∑ χ : DC d, zeta c n χ * chiDelta (W/χ.conductor) m c n := by
  rw [delta_high hc,sum_filter,← Equiv.sum_comp (Equiv.ofBijective join (join_bijective hd)),
    Fintype.sum_prod_type,Nat.totient_mul hd,Nat.cast_mul,mul_inv, mul_assoc]
  simp only [mul_sum,Equiv.ofBijective_apply,join_conductor hd,join_zeta,Nat.cast_mul]
  have hcm := (Nat.coprime_mul_iff_right.mp hc).2
  refine sum_congr rfl fun χ _ => ?_
  rw [delta_high hcm,sum_filter]
  simp only [mul_sum]
  have hp : 0 < (χ.conductor:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  refine sum_congr rfl fun ψ _ => ?_
  by_cases hh : W < (χ.conductor:ℝ)*ψ.conductor
  · have ht := (div_lt_iff₀ hp).mpr (by rwa [mul_comm] : W < (ψ.conductor:ℝ)*χ.conductor)
    rw [ite_eq_left hh,ite_eq_left ht];ring
  have ht := mt (div_lt_iff₀ hp).mp (by rwa [mul_comm] : ¬W < (ψ.conductor:ℝ)*χ.conductor)
  simp only [ite_eq_right hh,ite_eq_right ht,mul_zero]

theorem scale_delta [NeZero q] (hc : c.Coprime q) (hb : b₀.Coprime q)
    (he : (b₀:ZMod q)*c = a) (W : ℝ) (n : ℕ) :
    chiDelta W q c n = chiDelta W q (target a q) (b₀*n) := by
  have ha : (target a q:ZMod q) = (b₀:ZMod q)*c := (target_coe a).trans he.symm
  have hat := (ZMod.isUnit_iff_coprime (target a q) q).mp
    (by rw [ha];exact ((ZMod.isUnit_iff_coprime ..).mpr hb).mul ((ZMod.isUnit_iff_coprime ..).mpr hc))
  rw [delta_high hc,delta_high hat]
  refine congrArg _ (sum_congr rfl fun χ _ => ?_)
  rw [zeta,zeta,ha,Nat.cast_mul,map_mul,map_mul,map_mul]
  have hu := (ZMod.isUnit_iff_coprime ..).mpr hb
  have hh : conj (χ b₀) * χ b₀ = 1 := by
    rw [← PrimeVariance.char_inv χ _ hu, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
  rw [mul_mul_mul_comm,hh,one_mul]

end
end
end Collisions.Progressions
