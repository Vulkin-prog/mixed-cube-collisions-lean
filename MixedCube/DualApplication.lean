module

public import MixedCube.DualSpectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Global control on the long side without a dyadic split in the conductor -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


def largeTime (B : ℝ) (r k : ℕ) := Arc.length B (r*k)

theorem factor_floor {Y : ℝ} (hr : 0 < r) :
    (r*k ≤ ⌊Y⌋₊) ↔ k ≤ ⌊Y/r⌋₊ := by
  by_cases hk : k = 0
  · simp [hk]
  have hp := Nat.pos_of_ne_zero hk
  by_cases hy : 0 ≤ Y
  · rw [Nat.le_floor_iff hy,Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),
      Nat.cast_mul,mul_comm (k:ℝ)]
  · rw [Nat.floor_of_nonpos (not_le.mp hy).le,Nat.floor_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (not_le.mp hy).le (by positivity))]
    exact iff_of_false (Nat.not_le.mpr (Nat.mul_pos hr hp)) (Nat.not_le.mpr hp)

theorem global_long (h : Arc.Ranges p X B U V a b) (hh : r ∈ Icc 1 ⌊B⌋₊) :
    controlled V r ⌊B/r⌋₊ (largeTime B r) full := by
  obtain ⟨hr,ht⟩ := mem_Icc.mp hh
  have hb := zero_lt_one.trans_le h.size
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hh : 1 ≤ B/r := (one_le_div (by positivity)).mpr ((Nat.le_floor_iff hb.le).mp ht)
  have he : B^3 ≤ V := by
    apply le_of_sq_le_sq _ (by linarith [h.short,h.order])
    rw [← pow_mul,sq V]
    exact h.sixth.trans (h.prod.symm.trans_le
      (mul_le_mul_of_nonneg_right h.order (by linarith [h.order,h.short])))
  have hv := (zero_lt_one.trans_le h.size).trans_le (h.short.trans h.order)
  refine full_control hv (Nat.floor_pos.mpr hh)
    (show 1 ≤ 100*B/r by field_simp;linarith [(Nat.le_floor_iff hb.le).mp ht]) ?_ ?_
  · have hs : (⌊B/r⌋₊:ℝ) ≤ B := (Nat.floor_le (by positivity)).trans (div_le_self hb.le hr')
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
      (by positivity)) (by linarith)
  intro k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  unfold largeTime Arc.length
  rw [Nat.cast_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) hk')

end
end
end Collisions.Mass
