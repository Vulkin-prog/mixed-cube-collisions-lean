module

public import MixedCube.BoxTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pairing characters at two unrelated moduli -/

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
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


theorem sum_residues [NeZero q] {E : Type*} [AddCommMonoid E] (F : ZMod q → E) :
    ∑ i ∈ range q, F i = ∑ i : ZMod q, F i := by
  symm
  exact sum_bij' (fun i _ => i.val) (fun i _ => (i:ZMod q))
    (fun i _ => mem_range.mpr i.val_lt) (fun _ _ => mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i) (fun i hi => ZMod.val_cast_of_lt (mem_range.mp hi))
    (fun i _ => by rw [ZMod.natCast_zmod_val])

theorem level_product (χ : DC q) (ψ : DC d) (n : ℕ) :
    changeLevel (dvd_mul_right q d) χ n * conj (changeLevel (dvd_mul_left d q) ψ n) =
      χ n * conj (ψ n) := by
  simp only [lifted,Nat.coprime_mul_iff_right]
  by_cases hn : n.Coprime q
  · by_cases hm : n.Coprime d
    · simp only [ite_eq_left (And.intro hn hm)]
    have he := ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n d).mp hm)
    simp [hm,he]
  have he := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hn)
  simp [hn,he]

theorem dc_inverse (χ : DC q) (x : ZMod q) : χ⁻¹ x = conj (χ x) := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := χ.unit_norm_eq_one hu.unit
    have hc : χ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    rw [MulChar.inv_apply_eq_inv']
    apply mul_left_cancel₀ hc
    rw [mul_inv_cancel₀ hc, Complex.mul_conj', hn]
    simp
  rw [χ.map_nonunit hu,χ⁻¹.map_nonunit hu,map_zero]

theorem complete_orthogonal [NeZero q] [NeZero d] {ψ : DC d}
    (h : q.gcd d < χ.conductor) :
    ∑ n ∈ range (q*d), χ n * conj (ψ n) = 0 := by
  let χ' := changeLevel (dvd_mul_right q d) χ
  let ψ' := changeLevel (dvd_mul_left d q) ψ
  have he : χ' * ψ'⁻¹ ≠ 1 := by
    intro ht
    have he := congrArg conductor (mul_inv_eq_one.mp ht)
    dsimp only [χ',ψ'] at he
    rw [conductor_changeLevel,conductor_changeLevel] at he
    apply h.not_ge
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d (NeZero.pos _)) (Nat.dvd_gcd
      χ.conductor_dvd_level (he.symm ▸ ψ.conductor_dvd_level))
  refine Eq.trans ?_ ((sum_residues (χ' * ψ'⁻¹ : DC (q*d))).trans
    (MulChar.sum_eq_zero_of_ne_one he))
  refine sum_congr rfl fun n _ => ?_
  rw [MulChar.mul_apply,dc_inverse]
  exact (level_product χ ψ n).symm

theorem kernel_orthogonal [NeZero q] [NeZero d] (hc : c.Coprime q) (hb : b.Coprime d)
    (h : (q.gcd d:ℝ) ≤ W) (u v : ℕ) :
    ∑ m ∈ range (q*d), chiDelta W q c (u*m) * conj (chiDelta W d b (v*m)) = 0 := by
  simp only [Progressions.delta_high hc,Progressions.delta_high hb,map_mul,map_sum]
  simp only [mul_assoc, ← mul_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro χ hχ
  rw [sum_comm]
  apply sum_eq_zero
  intro ψ _
  have hx : q.gcd d < χ.conductor := by
    exact_mod_cast h.trans_lt (mem_filter.mp hχ).2
  have he := complete_orthogonal (ψ := ψ) hx
  let z := (q.totient:ℂ)⁻¹ * (conj (χ c) * χ u) *
    conj ((d.totient:ℂ)⁻¹ * (conj (ψ b) * ψ v))
  refine Eq.trans ?_ (show z * (∑ m ∈ range (q*d), χ m * conj (ψ m)) = 0 by rw [he,mul_zero])
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [z,zeta,Nat.cast_mul,map_mul]
  ring

end
end
end Collisions.Marked
