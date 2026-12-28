module

public import MixedCube.LevReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Combining terms with the same frequency -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℤ} {S₂ : Finset (ℤ × ℤ)} {f₂ : ℤ × ℤ → ℕ}
    {a₂' : ℤ × ℤ → ℂ} {i₁ i₂ : ℤ} {p₁ p₂ : ℤ × ℤ}

def collect (S : Finset ι) (f : ι → ℕ) (a : ι → ℂ) (i : ℕ) :=
  ∑ p ∈ S with f p = i, a p

def slice (S : Finset ι) (f : ι → ℕ) (i : ℕ) := S.filter fun p => f p = i

theorem collect_sum (hh : ∀ i ∈ S, f₀ i ∈ I) (a : ι → ℂ) (w : ℕ → ℂ) :
    (∑ i ∈ I, collect S f₀ a i * w i) = ∑ p ∈ S, a p * w (f₀ p) := by
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun i _ => ?_
  rw [collect,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem collect_le (ha : ∀ p ∈ S, ‖a₀ p‖ ≤ 1) (f : ι → ℕ) (i : ℕ) :
    ‖collect S f a₀ i‖ ≤ (slice S f i).card := by
  exact (norm_sum_le ..).trans ((sum_le_sum (fun p hp => ha p (mem_filter.mp hp).1)).trans_eq
    (by simp [slice]))

theorem collect_mass (ha : ∀ p ∈ S, ‖a₀ p‖ ≤ 1) (hh : ∀ i ∈ S, f₀ i ∈ I) :
    ∑ i ∈ I, ‖collect S f₀ a₀ i‖ ≤ S.card := by
  refine (sum_le_sum fun i _ => collect_le ha f₀ i).trans_eq ?_
  simpa only [slice,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to hh (fun _ => (1:ℝ))

theorem collect_energy (ha : ∀ p ∈ S, ‖a₀ p‖ ≤ 1) (hh : ∀ i ∈ S, f₀ i ∈ I)
    (hu : ∀ i ∈ I, ((slice S f₀ i).card:ℝ) ≤ A) (hn : 0 ≤ A) :
    ∑ i ∈ I, ‖collect S f₀ a₀ i‖^2 ≤ A*S.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (collect_mass ha hh) hn)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((collect_le ha _ i).trans (hu i hi)) (norm_nonneg _)

theorem collect_conj (S : Finset ι) (f : ι → ℕ) (a : ι → ℂ) :
    (fun i => conj (collect S f a i)) = collect S f (fun p => conj (a p)) := by
  ext1 i
  simp [collect]

end
end
end Collisions.Levels
