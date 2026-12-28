module

public import PrimeVariance.Phase
public import MixedCube.Consecutive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A positive mixture of Fejér kernels with logarithmically bounded spectrum -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {ι : Type*} {p n : ℕ} {x : ℝ}

def wave (S : Finset ι) (f : ι → ℝ) : ℝ := ‖∑ s ∈ S, phase (f s)‖^2

theorem wave_pos (S : Finset ι) (f : ι → ℝ) : 0 ≤ wave S f := sq_nonneg _

theorem wave_le (S : Finset ι) (f : ι → ℝ) : wave S f ≤ (S.card:ℝ)^2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  simp

theorem wave_complex (S : Finset ι) (f : ι → ℝ) :
    (wave S f:ℂ) = ∑ i ∈ S, ∑ j ∈ S, phase (f i-f j) := by
  rw [wave,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
  simp_rw [mul_sum,phase_sub]

theorem wave_expand (S : Finset ι) (f : ι → ℝ) :
    wave S f = ∑ i ∈ S, ∑ j ∈ S, (phase (f i-f j)).re := by
  simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re (wave_complex S f)

def peak (n : ℕ) (x : ℝ) := wave (range n) (fun i => i*x) / (n:ℝ)^2
def band (p : ℕ) (x : ℝ) := ∑ t ∈ Icc 1 p, peak t x

theorem peak_nonneg (n : ℕ) (x : ℝ) : 0 ≤ peak n x :=
  div_nonneg (wave_pos ..) (sq_nonneg _)

theorem band_nonneg (p : ℕ) (x : ℝ) : 0 ≤ band p x :=
  sum_nonneg fun _ _ => peak_nonneg ..

theorem peak_near (hn : 0 < n) (hx : 6*n*|x| ≤ 1) : 1/4 ≤ peak n x := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ)/2 ≤ ‖∑ i ∈ range n, phase (i*x)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc
      _ = ∑ _i ∈ range n, (1/2:ℝ) := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hu : 6*(i*|x|) ≤ 1 := by
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (by gcongr; exact (mem_range.mp hi).le)
            (abs_nonneg x)).trans hx
        have hh := phase_re_half (by positivity) hu
        rcases le_total 0 x with he|he
        · rwa [abs_of_nonneg he] at hh
        · rwa [abs_of_nonpos he,mul_neg,phase_neg,Complex.conj_re] at hh
  rw [peak,wave,le_div_iff₀ (by positivity)]
  exact le_trans (by linarith : 1/4*(n:ℝ)^2 ≤ ((n:ℝ)/2)^2)
    (pow_le_pow_left₀ (by positivity) h _)

theorem band_near (hp : 0 < p) {V : ℝ} (hv : V ≤ p) (hx : 6*V*|x| ≤ 1) :
    V ≤ 8*band p x := by
  have h1 : 1/4 ≤ band p x := by
    refine le_trans ?_ (single_le_sum (f := fun t => peak t x)
      (fun _ _ => peak_nonneg ..) (mem_Icc.mpr ⟨le_rfl,hp⟩))
    norm_num [peak,wave]
  have h2 : (⌊V⌋₊:ℝ)/4 ≤ band p x := by
    calc
      _ = ∑ _i ∈ Icc 1 ⌊V⌋₊, (1/4:ℝ) := by simp [Nat.card_Icc]; ring
      _ ≤ ∑ t ∈ Icc 1 ⌊V⌋₊, peak t x := by
        refine sum_le_sum fun i hi => peak_near (mem_Icc.mp hi).1 ?_
        have hh := (Nat.le_floor_iff' (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega)).mp (mem_Icc.mp hi).2
        exact (mul_le_mul_of_nonneg_right (show (6:ℝ)*i ≤ 6*V by gcongr) (abs_nonneg x)).trans hx
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right ((Nat.floor_mono hv).trans_eq (Nat.floor_natCast _)))
          fun _ _ _ => peak_nonneg ..
  linarith [Nat.lt_floor_add_one V]

end
end
end Collisions.Pairs
