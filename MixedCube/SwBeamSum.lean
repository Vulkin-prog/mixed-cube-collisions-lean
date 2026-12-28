module

public import MixedCube.SwArena
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Completing all moduli and bounding the coincident terms -/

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
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}

def rays (C : ℝ) (N r d t : ℕ) (m j : ℤ) :=
  FreeNumerator.e d (j*t) * radial C N r m j

def sweep (C : ℝ) (N r b n d t : ℕ) (m : ℤ) :=
  ∑ c ∈ arena C N r, (weight (c/C):ℂ)*beam c b n d t N m

theorem sweep_eq (hp : 0 < C) (hb : 0 < b) (hd : d ∣ b)
    (hc : ∀ c ∈ arena C p r, d.Coprime c)
    (n t : ℕ) (m : ℤ) :
    sweep C p r b n d t m =
      (∑ i ∈ range (n*d), ∑ j ∈ range (n*d), rays C p r d t m ((i:ℤ)-j)) /
        ((n*d:ℕ):ℂ)^2 := by
  have he (c) (hh : c ∈ arena C p r) :
      (weight (c/C):ℂ)*beam c b n d t p m =
      (weight (c/C):ℂ)*(∑ i ∈ range (n*d), ∑ j ∈ range (n*d),
        kernelTerm c p d t m ((i:ℤ)-j))/((n*d:ℕ):ℂ)^2 := by
    have : NeZero c := ⟨((arena_iff hp).mp hh).1.ne'⟩
    rw [beam_eq hb hd (hc c hh),mul_div_assoc]
  rw [sweep,sum_congr rfl he,← sum_div]
  congr 1
  simp only [mul_sum,rays,radial]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => by rw [kernelTerm,mul_left_comm]

theorem sweep_norm (hp : 0 < C) (hb : 0 < b) (hd : d ∣ b)
    (hc : ∀ c ∈ arena C p r, d.Coprime c)
    (hn : 0 < n) (hu : ((n*d:ℕ):ℝ) ≤ C/2) (t : ℕ) (m : ℤ) :
    ‖sweep C p r b n d t m‖ ≤ 10*C^2/(n*d) := by
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => 2*(C/(n*d))) ?_) ?_
  · intro c hh
    obtain ⟨hl,hr,_⟩ := arena_size hp hh
    have : NeZero c := ⟨hl.ne'⟩
    have ht := beam_norm hb hd (hc c hh) hn (Nat.cast_le.mp (hu.trans hr)) t p m
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nn _)]
    refine (mul_le_mul_of_nonneg_left ht (weight_nn _)).trans ?_
    have he : weight (c/C)*c ≤ C := by
      rw [weight,div_div_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
      exact mul_le_of_le_one_left hp.le (DICutoff.phi_bounds ..).2
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right he (by positivity)).trans (by have := (show 0 ≤ C/((n:ℝ)*d) by positivity);linarith)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (arena_card hp p r) (by positivity : 0 ≤ 2*(C/((n:ℝ)*d)))).trans_eq
    (by ring)

end
end
end Collisions.Switch
