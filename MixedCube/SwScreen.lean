module

public import MixedCube.SwMerge
public import MixedCube.SwBeamPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common positive quadratic form for the switched sum -/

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

def screen (C : ℝ) (w r B n : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ c ∈ arena C w r, (weight (c/C):ℂ) * light (c*B) (n*B) (f c)

theorem screen_sum (C : ℝ) (w r B n : ℕ) (I : Finset ι) (f : ι → ℕ → ℕ → ℂ) :
    screen C w r B n (fun c k => ∑ i ∈ I, f i c k) =
      ∑ i ∈ I, screen C w r B n (f i) := by
  simp only [screen,light,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem screen_mul (C : ℝ) (w r B n : ℕ) (a : ℂ) (f : ℕ → ℕ → ℂ) :
    screen C w r B n (fun c k => a * f c k) = a*screen C w r B n f := by
  simp only [screen,light,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Joint
variable (j₁ : Joint e₁ e₂ l₁ l₂)

theorem screen_eq (hp : 0 < C) (hw : 0 < w) (hr : 0 < r)
    (b B n : ℕ) (o a : ℤ) (i j : ℕ) :
    screen C w r B n (fun c k => gateTone b w r e₁ l₁ c k o a i *
      conj (gateTone b w r e₂ l₂ c k o a j)) =
      ∑ μ ∈ j₁.classes b w r o,
        sweep C (j₁.level w) (r*j₁.z) B n (j₁.width r w) μ (j₁.gap a (i,j)) := by
  have hs : arena C (j₁.level w) (r*j₁.z) ⊆ arena C w r := by
    intro c hc
    obtain ⟨hl,hu,hv,ht⟩ := (arena_iff hp).mp hc
    have hh := ((j₁.core w c r).mp ⟨hu,hv⟩).1
    rw [Nat.coprime_mul_iff_right] at hh
    exact (arena_iff hp).mpr ⟨hl,hh.1.symm,hh.2,ht⟩
  rw [screen,← sum_subset hs]
  · simp only [sweep,beam,light]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨_,hu,hv,_⟩ := (arena_iff hp).mp hc
    simp_rw [j₁.merge hw hr hu hv]
    simp only [mul_sum]
    rw [sum_comm]
  intro c hc hn
  obtain ⟨hl,hu,hv,ht⟩ := (arena_iff hp).mp hc
  have he : ¬((j₁.level w).Coprime c ∧ c.Coprime (r*j₁.z)) :=
    fun hh => hn ((arena_iff hp).mpr ⟨hl,hh.1,hh.2,ht⟩)
  simp only [light,j₁.vanish (hu.symm.mul_right hv) he,mul_zero,sum_const_zero]

end Joint

end
end
end Collisions.Switch
