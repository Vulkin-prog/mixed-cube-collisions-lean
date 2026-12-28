module

public import MixedCube.MultiplyTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single absolute character sum covers every unit class -/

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

def charge (P : Test) (I : Finset ℕ) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ χ ∈ pool I q, ‖readChar P χ‖

theorem charge_nn (P : Test) (I : Finset ℕ) (q : ℕ) : 0 ≤ charge P I q := by
  unfold charge;positivity

theorem charge_ok (P : Test) (I J : Finset ℕ) (h : I ⊆ J) (q : ℕ) :
    charge P I q ≤ charge P J q :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (by intro χ hc; exact mem_pool.mpr (h (mem_pool.mp hc)))
    (fun _ _ _ => norm_nonneg _)) (by positivity)

theorem point_read (P : Test) (χ : DC q) (c : ℕ) :
    point P c χ = (q.totient:ℂ)⁻¹ * (conj (χ c) * readChar P χ) := by
  rw [point,readChar,← smul_eq_mul (conj (χ c)),← map_smul]
  rfl

theorem sum_charge (P : Test) (I : Finset ℕ) (q c : ℕ) :
    ‖∑ χ ∈ pool I q, point P c χ‖ ≤ charge P I q := by
  rw [charge,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun χ _ => ?_)
  rw [point_read,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (by positivity)

theorem sum_high [NeZero q] (hc : c.Coprime q) (W : ℝ) (P : Test) :
    error P W q c = ∑ χ : DC q with W < (χ.conductor:ℝ), point P c χ := by
  rw [sum_point,error]
  exact congrArg P (funext fun n => delta_high hc W n)

theorem window_eq [NeZero q] (W D : ℝ) :
    pool (window W D) q = univ.filter (fun χ : DC q =>
      W < (χ.conductor:ℝ) ∧ (χ.conductor:ℝ) ≤ D) := by
  ext χ
  rw [mem_pool,in_window (Nat.pos_of_ne_zero χ.conductor_ne_zero),mem_filter,
    and_iff_right (mem_univ _)]

theorem error_top [NeZero q] (hc : c.Coprime q) (h : (q:ℝ) ≤ D) (W : ℝ) (P : Test) :
    ‖error P W q c‖ ≤ charge P (window W D) q := by
  rw [sum_high hc]
  refine le_trans ?_ (sum_charge P _ q c)
  rw [window_eq]
  have he (χ : DC q) : (χ.conductor:ℝ) ≤ D :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level)).trans h
  simp only [he,and_true]
  exact le_rfl

theorem error_change [NeZero q] (hc : c.Coprime q) (h : W ≤ D) (P : Test) :
    ‖error P W q c‖ ≤ ‖error P D q c‖ + charge P (window W D) q := by
  have he : error P W q c = error P D q c + ∑ χ ∈ pool (window W D) q, point P c χ := by
    rw [sum_high hc,sum_high hc,window_eq,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun χ _ => ?_
    split_ifs <;> grind
  rw [he]
  exact (norm_add_le ..).trans (add_le_add le_rfl (sum_charge P _ q c))

end
end
end Collisions.Progressions
