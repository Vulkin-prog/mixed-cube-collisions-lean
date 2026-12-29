module

public import MixedCube.SwGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Equal integer products and the cost of the zero difference -/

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

def hits (I : Finset ℕ) (p q : ℕ × ℕ) :=
  (I ×ˢ I).filter fun z => p.1*z.1*q.2 = q.1*z.2*p.2

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

theorem gap_identity (a : ℤ) (i j : ℕ) :
    j₁.gap a (i,j)*(j₁.z*j₁.g:ℤ) =
    a*(((e₁*i*l₂:ℕ):ℤ)-((e₂*j*l₁:ℕ):ℤ)) := by
  simp only [gap,Levels.chord,j₁.eLeft,j₁.eRight,j₁.lLeft,j₁.lRight]
  push_cast;ring

theorem gap_zero (ha : a₁ ≠ 0) (p : ℕ × ℕ) :
    j₁.gap a₁ p = 0 ↔ e₁*p.1*l₂ = e₂*p.2*l₁ := by
  obtain ⟨i,j⟩ := p
  have hh := congrArg (· = (0:ℤ)) (j₁.gap_identity a₁ i j)
  have := j₁.zp
  have := j₁.gp
  simpa only [mul_eq_zero,ha,false_or,or_false,show (j₁.z:ℤ) ≠ 0 by positivity,
    show (j₁.g:ℤ) ≠ 0 by positivity,sub_eq_zero,Int.natCast_inj] using Iff.of_eq hh

theorem split_bill (ha : a₁ ≠ 0) (C : ℝ) (I : Finset ℕ) (w r B n : ℕ)
    (t : ℤ) (μ : ℕ) :
    (∑ z ∈ I ×ˢ I, j₁.pairBill C w r B n a₁ t μ z) =
    (∑ z ∈ hits I (e₁,l₁) (e₂,l₂), j₁.pairBill C w r B n a₁ t μ z) +
    ∑ z ∈ nonzero I I j₁.u j₁.v (a₁*j₁.a) (-a₁*j₁.b), j₁.pairBill C w r B n a₁ t μ z := by
  have he : hits I (e₁,l₁) (e₂,l₂) = (I ×ˢ I).filter (fun z => j₁.gap a₁ z = 0) :=
    filter_congr fun z _ => (j₁.gap_zero ha z).symm
  rw [he]
  exact (sum_filter_add_sum_filter_not _ (fun z => j₁.gap a₁ z = 0) _).symm

theorem width_ge (hw : 0 < w) (r : ℕ) : r*e₁ ≤ j₁.width r w := by
  have he : r*e₁*w ≤ j₁.width r w := by
    rw [width,join]
    conv_lhs => rw [j₁.eLeft,← mul_assoc]
    exact Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ j₁.bp)
  exact (Nat.le_mul_of_pos_right _ hw).trans he

end Joint

end
end
end Collisions.Switch
