module

public import MixedCube.SwWeighted
public import MixedCube.DegreePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Positive weights on the original ranges of the modulus and coefficient -/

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
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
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
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}

def cells (C : ℝ) (w r : ℕ) := (box C).filter fun c => w.Coprime c ∧ c.Coprime r

def sheet (C K : ℝ) (w r : ℕ) := cells C w r ×ˢ box K

theorem mem_sheet (z : ℕ × ℕ) : z ∈ sheet C K w r ↔
    (z.1 ∈ box C ∧ w.Coprime z.1 ∧ z.1.Coprime r) ∧ z.2 ∈ box K := by
  simp only [sheet,cells,mem_product,mem_filter]

theorem sheet_card (hc : 0 ≤ C) (hk : 0 ≤ K) (w r : ℕ) :
    ((sheet C K w r).card:ℝ) ≤ 4*C*K := by
  have hh : ((cells C w r).card:ℝ) ≤ 2*C := (Nat.cast_le.mpr
    (card_le_card (filter_subset _ _))).trans (FreeNumerator.card_box hc)
  rw [sheet,card_product,Nat.cast_mul]
  exact (mul_le_mul hh (FreeNumerator.card_box hk) (by positivity) (by positivity)).trans_eq (by ring)

theorem weight_lower (hc : 0 < C) (hi : c ∈ box C) : 1/2 ≤ weight (c/C) := by
  obtain ⟨hl,hu⟩ := (mem_box hc.le).mp hi
  exact weight_dyad ((one_le_div hc).mpr hl.le) ((div_le_iff₀ hc).mpr hu)

theorem into_arena (hc : 0 < C) : cells C w r ⊆ arena C w r := by
  intro c hh
  obtain ⟨hi,hu,hv⟩ := mem_filter.mp hh
  refine (arena_iff hc).mpr ⟨(boxed hc.le hi).1,hu,hv,?_⟩
  intro he
  have ht := weight_lower hc hi
  rw [weight,he,zero_div] at ht
  norm_num at ht

namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h


theorem lit (hc : c ∈ box C) (hk : k ∈ box K) (hd : 0 < d) :
    k ∈ range (c*d) ∧ 1/4 ≤ lamp (c*d) (mark C K*d) k := by
  have hp := (boxed h.cp.le hc).1
  have hn := h.markPos
  have hu : 6*mark C K*k < c := by
    have hh := (mem_box h.cp.le).mp hc
    have hl := (boxed h.kp.le hk).2
    have hm := h.markK
    have := h.kp
    have : 6*(mark C K:ℝ)*k < c := by nlinarith
    exact_mod_cast this
  have hk' : k < c := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hu
  refine ⟨mem_range.mpr (hk'.trans_le (Nat.le_mul_of_pos_right _ hd)),
    lamp_near (by positivity) (by positivity) ?_⟩
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d hu.le)

end Deck

end
end
end Collisions.Switch
