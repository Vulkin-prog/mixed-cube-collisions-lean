module

public import MixedCube.PeriodInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform Fourier truncation on a common symmetric band -/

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
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}

def band (n : ℕ) := (Icc (-(n:ℤ)) n).erase 0

theorem mem_band : s ∈ band n ↔ s ≠ 0 ∧ s.natAbs ≤ n := by
  rw [band,mem_erase,mem_Icc]
  omega

theorem band_card (n : ℕ) : (band n).card = 2*n := by
  rw [band,card_erase_of_mem (by simp),Int.card_Icc]
  omega

def trunc (P : Test) (q c n : ℕ) := ∑ s ∈ band n, harmonic P q c s

variable [NeZero q]

theorem band_subset (hn : 2*n < q) : band n ⊆ (reps q).erase 0 := by
  intro s hs
  rw [mem_band] at hs
  rw [mem_erase,mem_reps,Set.mem_Ioc]
  omega

theorem off_band (hs : s ∈ (reps q).erase 0 \ band n) :
    |-(s:ℝ)/q| ≤ 1/2 ∧ (n:ℝ)/q ≤ |-(s:ℝ)/q| := by
  have hp := NeZero.pos q
  rw [Finset.mem_sdiff,mem_erase,mem_reps,Set.mem_Ioc,mem_band] at hs
  rw [abs_div,abs_neg,Nat.abs_cast]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show |s| * 2 ≤ (q:ℤ) by rw [← Int.natCast_natAbs]; omega)
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show (n:ℤ) ≤ |s| by rw [← Int.natCast_natAbs]; omega))
    (by positivity)

theorem truncate [NeZero d] (hq : q ∣ d) (hn : 2*n < q) (hl : 0 < l)
    (hy : Y*q ≤ l*(n:ℝ)) (hp : 0 < Y) :
    ‖centre (smooth t k j l) d (rawTest q c) - trunc (smooth t k j l) q c n‖ ≤
      Y⁻¹^j * k := by
  have hq' := NeZero.pos q
  let R := (reps q).erase 0 \ band n
  have hr : R.card ≤ q := by
    refine le_trans (card_le_card ((sdiff_subset).trans (erase_subset _ _))) ?_
    exact card_reps.le
  rw [centred_sum hq,trunc,← sum_sdiff_eq_sub (band_subset hn)]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => Y⁻¹^j * k / q) ?_).trans ?_)
  · intro s hs
    obtain ⟨hb,hk⟩ := off_band hs
    have hu : Y ≤ (l:ℝ) * |-(s:ℝ)/q| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity))
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact hy
    rw [harmonic,norm_mul,norm_e,mul_one,step,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (smooth_decay hl hb hu hp) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

end
end
end Collisions.Marked
