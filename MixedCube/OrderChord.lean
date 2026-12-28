module

public import MixedCube.Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A chord bound using only additive orders and orthogonality -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable [NeZero q]


theorem wave_steps (ξ : ZMod q) (n : ℕ) :
    ‖1-wave ξ (n:ZMod q)‖ ≤ n * ‖1-wave ξ 1‖ := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,wave_shift,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (wave ξ n) _).trans (add_le_add ih ?_)
    rw [← mul_one_sub,norm_mul,wave_norm,one_mul]

theorem wave_residue (he : (n:ZMod q)*ξ = 0) (x : ZMod q) :
    wave ξ x = wave ξ ((x.val%n:ℕ):ZMod q) := by
  have hh : x = ((x.val%n:ℕ):ZMod q)+(n:ZMod q)*(x.val/n:ℕ) := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  conv_lhs => rw [hh]
  rw [wave_shift,wave_scale,he,wave_zero,mul_one]

theorem chord (he : ξ ≠ 0) :
    1 ≤ (addOrderOf ξ:ℝ) * ‖1-wave ξ 1‖ := by
  let n := addOrderOf ξ
  have ht : (n:ZMod q)*ξ = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero _
  have hu : 𝔼 x, (1-wave ξ x) = 1 := by
    rw [expect_sub_distrib,wave_mean,ite_eq_right he,sub_zero,Fintype.expect_const]
  calc
    (1:ℝ) = ‖𝔼 x, (1-wave ξ x)‖ := by rw [hu,norm_one]
    _ ≤ _ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans
        ((expect_le_expect (g := fun _ => (n:ℝ) * ‖1-wave ξ 1‖)
          (fun x _ => ?_)).trans_eq (Fintype.expect_const _))
      rw [wave_residue ht x]
      exact (wave_steps ..).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.mod_lt x.val (addOrderOf_pos ξ)).le) (norm_nonneg _))

theorem face_order {ν : ι → ZMod q} (hs : #S = 4) (hb : ∀ i, (addOrderOf (ν i):ℝ) ≤ B) :
    (addOrderOf (∑ i ∈ S, ν i):ℝ) ≤ B^4 := by
  have he : addOrderOf (∑ i ∈ S, ν i) ∣ ∏ i ∈ S, addOrderOf (ν i) := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [smul_sum]
    exact sum_eq_zero fun i hi =>
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_prod_of_mem _ hi)
  have ht : (addOrderOf (∑ i ∈ S, ν i):ℝ) ≤ ((∏ i ∈ S, addOrderOf (ν i):ℕ):ℝ) :=
    by exact_mod_cast Nat.le_of_dvd (prod_pos fun i _ => addOrderOf_pos (ν i)) he
  rw [Nat.cast_prod] at ht
  exact ht.trans ((prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hb i)).trans_eq
    (by rw [prod_const,hs]))

end
end
end Collisions.Separate
