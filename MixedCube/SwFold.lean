module

public import MixedCube.SwPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One positive kernel for all pairs of progressions -/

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
open Pairs (peak peak_near peak_nonneg)

def lamp (q n k : ℕ) := peak n (k/(q:ℝ))

theorem lamp_nn (q n k : ℕ) : 0 ≤ lamp q n k := peak_nonneg ..

theorem lamp_near (hn : 0 < n) (hq : 0 < q) (hk : 6*n*k ≤ q) :
    1/4 ≤ lamp q n k := by
  apply peak_near hn
  rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/q),← mul_div_assoc,div_le_one (by positivity)]
  exact_mod_cast hk

theorem lamp_eq (hq : 0 < q) (n : ℕ) (he : (i:ZMod q) = j) :
    lamp q n i = lamp q n j := by
  have hh := e_eq_of_mod (u:=(i:ℤ)) (v:=(j:ℤ)) hq (by simpa using he)
  simp only [FreeNumerator.e,Int.cast_natCast,FreeNumerator.phase_agrees] at hh
  simp only [lamp,peak_eq,PrimeVariance.Height.comb,PrimeVariance.phase_nat_mul,hh]

theorem lamp_fold (hq : 0 < q) (hd : 0 < d) (n k : ℕ) :
    ∑ i ∈ range d, lamp (q*d) (n*d) (i*q+k) = lamp q n k := by
  let x := (k:ℝ)/(q*d)
  have he (i : ℕ) : lamp (q*d) (n*d) (i*q+k) = lamp q n k * peak d (x+i/d) := by
    have hh : (((i*q+k:ℕ):ℝ)/((q*d:ℕ):ℝ)) = x + i/d := by
      unfold x;push_cast;field_simp;ring
    have ht : (d:ℝ)*(x+i/d) = k/q+(i:ℝ) := by unfold x;field_simp
    rw [lamp,hh,peak_product,ht,peak_eq,comb_period,← peak_eq,lamp]
  simp_rw [he]
  rw [← mul_sum,peak_total hd le_rfl,div_self (by positivity),mul_one]

def light (q n : ℕ) (f : ℕ → ℂ) :=
  ∑ k ∈ range q, (lamp q n k:ℂ)*f k

theorem light_fold (hq : 0 < q) (hd : 0 < d)
    (hf : ∀ i j : ℕ, (i:ZMod q) = j → α i = α j) (n : ℕ) :
    light (q*d) (n*d) α = light q n α := by
  have he (i j : ℕ) : α (i*q+j) = α j := hf _ _ (by simp)
  rw [light,light,show range (q*d) = range (d*q) by rw [Nat.mul_comm q d]]
  rw [split_range,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [he]
  rw [← sum_mul,← Complex.ofReal_sum,lamp_fold hq hd]

end
end
end Collisions.Switch
