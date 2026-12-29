module

public import MixedCube.SwCountDiag
public import PrimeVariance.ShiftCongruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the divisors of nonzero differences -/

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
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}

def toll (r l m : ℕ) : ℝ := if l ≡ m [MOD r] then √(l.gcd m : ℝ) else 0

theorem toll_nn (r l m : ℕ) : 0 ≤ toll r l m := by unfold toll;split <;> positivity

theorem count_diff (hx : Ambient X ε) (hl : 0 < l)
    (hu : (l:ℝ) ≤ X^20) (hv : (m:ℝ) ≤ X^20) (hne : l ≠ m) :
    ∑ r ∈ upto R, toll r l m ≤ X^ε * (l.gcd m : ℝ) := by
  have h0 := hx.xp
  have aux {i j : ℕ} (h : i < j) (hj : (j:ℝ) ≤ X^20) :
      (((upto R).filter fun r => i ≡ j [MOD r]).card:ℝ) ≤ X^ε := by
    refine le_trans (b:=tau (j-i)) (Nat.cast_le.mpr <| card_le_card ?_) (hx.tau_bound ?_)
    · exact fun r h' => Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp h').2,by omega⟩
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans hj
  have h' : (((upto R).filter fun r => l ≡ m [MOD r]).card:ℝ) ≤ X^ε := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact aux h hv
    simpa only [Nat.ModEq.comm (a:=m)] using aux h hu
  simp only [toll,← sum_filter,sum_const,nsmul_eq_mul]
  have hg : (1:ℝ) ≤ ↑(l.gcd m) := by exact_mod_cast Nat.gcd_pos_of_pos_left m hl
  exact mul_le_mul h' (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    (by positivity) (by positivity)

theorem sum_box_gcd (hx : Ambient X ε) (hp : 0 ≤ L)
    (hl : 0 < l) (hu : (l:ℝ) ≤ X^20) :
    ∑ m ∈ box L, (l.gcd m:ℝ) ≤ X^ε * (2*L) := by
  have h0 := hx.xp
  have hs : box L ⊆ Ioc 0 ⌊2*L⌋₊ := fun m hm =>
    mem_Ioc.mpr ⟨(boxed hp hm).1,Nat.le_floor (boxed hp hm).2⟩
  have hh : ∑ m ∈ Ioc 0 ⌊2*L⌋₊, (l.gcd m:ℝ) ≤ tau l * (⌊2*L⌋₊:ℝ) := by
    unfold tau
    exact_mod_cast PrimeVariance.Sift.sum_gcd_le hl ⌊2*L⌋₊
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
    (hh.trans (mul_le_mul (hx.tau_bound hu) (Nat.floor_le (by positivity)) (by positivity) (by positivity)))

end
end
end Collisions.Switch
