module

public import MixedCube.BlockSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Mean subtraction for convex combinations of intervals -/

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


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}

def centre (P : Test) (q : ℕ) := P - (P 1 / q) • block 0 q

theorem centre_apply (F : ℕ → ℂ) :
    centre P q F = P F - P 1 / q * ∑ m ∈ range q, F m := by
  simp [centre,block_zero]

theorem centre_raw [NeZero q] (hd : d ∣ q) (c : ℕ) :
    centre P q (rawTest d c) = P (rawTest d c) - P 1 / d := by
  obtain ⟨j,rfl⟩ := hd
  have hp := NeZero.pos (d*j)
  have hd := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hp
  have hj := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hp
  have : NeZero d := ⟨hd.ne'⟩
  simp only [centre,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,block_multiple,
    Nat.cast_mul]
  field_simp

theorem block_budget [NeZero q] (t k : ℕ) : Budget q (centre (block t k) q) 1 := by
  intro d hd F hF
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  by_cases hf : ∀ n, F n = 0
  · rw [show F = 0 from funext hf,map_zero,norm_zero]
    exact zero_le_one
  push Not at hf
  obtain ⟨c,hc⟩ := hf
  rw [hF c hc,centre_raw hd,block_mass]
  exact block_error c t k

def blocks (E : Finset ι) (t : ι → ℕ) (k : ℕ) : Test :=
  (E.card:ℂ)⁻¹ • ∑ i ∈ E, block (t i) k

variable {b₀ : ι → ℕ}

theorem blocks_apply (F : ℕ → ℂ) : blocks E b₀ k F =
    (E.card:ℂ)⁻¹ * ∑ i ∈ E, block (b₀ i) k F := by
  simp only [blocks,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

theorem blocks_mass (hE : E.Nonempty) (b₀ : ι → ℕ) (k : ℕ) :
    blocks E b₀ k 1 = k := by
  have hc : (E.card:ℂ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  rw [blocks_apply]
  simp only [block_mass,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc]

theorem blocks_budget [NeZero q] (E : Finset ι) (b₀ : ι → ℕ) (k : ℕ) :
    Budget q (centre (blocks E b₀ k) q) 1 := by
  intro d hd F hF
  have he : centre (blocks E b₀ k) q F =
      (E.card:ℂ)⁻¹ * ∑ i ∈ E, centre (block (b₀ i) k) q F := by
    simp only [centre_apply,blocks_apply,sum_sub_distrib,← sum_mul,← sum_div]
    ring
  rw [he,norm_mul,norm_inv,Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le_of_le E
    (fun i _ => block_budget (b₀ i) k d hd F hF)) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

end
end
end Collisions.Marked
