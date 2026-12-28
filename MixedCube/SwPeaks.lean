module

public import MixedCube.PowerBand
public import MixedCube.LevCrossing
public import PrimeVariance.FejerGrid
public import MixedCube.PositiveBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact scaling of a positive finite Fourier kernel -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}

open PrimeVariance.Height (comb comb_energy)
open Pairs (peak peak_near peak_nonneg)

theorem split_range {A : Type*} [AddCommMonoid A] (n m : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (n*m), f i = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem comb_mul (n m : ℕ) (x : ℝ) :
    comb (n*m) x = comb n (m*x) * comb m x := by
  rw [comb,split_range,comb,comb,sum_mul_sum]
  simp only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,PrimeVariance.phase_add]

theorem comb_period (n i : ℕ) (x : ℝ) : comb n (x+i) = comb n x := by
  have he : PrimeVariance.phase i = 1 :=
    PrimeVariance.phase_eq_one.mpr ⟨i,by simp⟩
  simp only [comb,mul_add,PrimeVariance.phase_add,PrimeVariance.phase_nat_mul,he,one_pow,mul_one]

theorem comb_flip (n : ℕ) (x : ℝ) : comb n (-x) = conj (comb n x) := by
  simp only [comb,mul_neg,PrimeVariance.phase_neg,map_sum]

theorem peak_eq (n : ℕ) (x : ℝ) : peak n x = ‖comb n x‖^2 / (n:ℝ)^2 := rfl

theorem peak_product (n m : ℕ) (x : ℝ) : peak (n*m) x = peak n (m*x)*peak m x := by
  rw [peak_eq,comb_mul,norm_mul,peak_eq,peak_eq,Nat.cast_mul,mul_pow,mul_pow,mul_div_mul_comm]

theorem peak_total (hn : 0 < n) (hm : n ≤ m) (x : ℝ) :
    ∑ i ∈ range m, peak n (x+i/m) = (m:ℝ)/n := by
  have he (i : ℕ) : peak n (x+i/m) = ‖comb n (-x-i/m)‖^2 / (n:ℝ)^2 := by
    rw [peak_eq,← neg_add',comb_flip,Complex.norm_conj]
  simp_rw [he]
  rw [← sum_div,comb_energy hn hm]
  field_simp

end
end
end Collisions.Switch
