module

public import MixedCube.SwLampPhase
public import MixedCube.LevFullJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite completion of the progression with kernel length proportional to its period -/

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

def kernelTerm (c N d t : ℕ) (m j : ℤ) :=
  FreeNumerator.e d (j*t) * klo c N m j

theorem beam_eq [NeZero c] (hb : 0 < b) (hd : d ∣ b) (hg : d.Coprime c)
    (n t N : ℕ) (m : ℤ) :
    beam c b n d t N m =
      (∑ i ∈ range (n*d), ∑ j ∈ range (n*d),
        kernelTerm c N d t m ((i:ℤ)-j)) / ((n*d:ℕ):ℂ)^2 := by
  have hp := Nat.pos_of_dvd_of_pos hd hb
  rw [beam_units hb hd hg]
  simp_rw [lamp_phase hp,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [kernelTerm,Levels.klo_eq,Kloosterman.sum,mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_assoc,← ch_add,ch_std]

theorem weight_two (x : ℝ) : weight x ≤ 2 := by
  by_cases h : cutoff x = 0
  · simp [weight,h]
  have hx := (Levels.cutoff_nonzero h).1
  have he : cutoff x ≤ 1 := (Erdos287.DICutoff.phi_bounds ..).2
  exact (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)

end
end
end Collisions.Switch
