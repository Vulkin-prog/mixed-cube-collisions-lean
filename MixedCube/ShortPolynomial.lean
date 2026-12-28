module

public import MixedCube.DualApplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The shortened polynomial and the common small box -/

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


theorem left_control (h : Arc.Ranges p X B U V a b) (hh : r ∈ Icc 1 ⌊B⌋₊)
    (hl : ∑ k ∈ Icc 1 ⌊B/r⌋₊, Λ k ^ 2 ≤ 1) :
    controlled U r ⌊B/r⌋₊ (largeTime B r) Λ := by
  intro d hd c hc
  have hb := zero_lt_one.trans_le h.size
  obtain ⟨hl',hu⟩ := mem_Icc.mp hd
  have hr : 0 < r := (mem_Icc.mp hh).1
  have hu' := hb.trans_le h.short
  refine le_trans (sum_le_sum (g := fun k => Λ k ^ 2 * gridCost) ?_) ?_
  · intro k hk
    obtain ⟨hk,ht⟩ := mem_Icc.mp hk
    have hh := (Nat.le_floor_iff hb.le).mp ((factor_floor hr).mpr ht)
    refine mul_le_mul_of_nonneg_left (one_level hl' hu' hk ?_ ?_ hc) (sq_nonneg _)
    · rw [largeTime,Arc.length,one_le_div (by positivity)]
      linarith
    · have h₀ : (0:ℝ) < k := by exact_mod_cast hk
      have h₁ : (0:ℝ) < d := by exact_mod_cast hl'
      rw [largeTime,Arc.length,Nat.cast_mul]
      field_simp
      nlinarith [mul_le_mul h.short (Nat.cast_le.mpr hu : (d:ℝ) ≤ r) (by positivity) hu'.le]
  rw [← sum_mul]
  exact mul_le_of_le_one_left grid_pos.le hl

theorem box_control (hz : 1 ≤ Z) (hu : Z^3 ≤ U) (hh : r ∈ Icc 1 ⌊Z⌋₊) :
    controlled U r ⌊Z/r⌋₊ (fun _ => 100*Z) full := by
  obtain ⟨hr,ht⟩ := mem_Icc.mp hh
  have hp := zero_lt_one.trans_le hz
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hh : 1 ≤ Z/r := (one_le_div (by positivity)).mpr ((Nat.le_floor_iff hp.le).mp ht)
  have he : (⌊Z/r⌋₊:ℝ) ≤ Z/r := Nat.floor_le (by positivity)
  have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
  refine full_control hu' (Nat.floor_pos.mpr hh)
    (by linarith : 1 ≤ 100*Z) ?_ (fun _ _ => le_rfl)
  calc
    _ ≤ (Z/r)^2*(100*Z)*r := by gcongr
    _ = 100*Z^3/r := by field_simp
    _ ≤ 100*Z^3 := div_le_self (by positivity) hr'
    _ ≤ _ := by gcongr

end
end
end Collisions.Mass
