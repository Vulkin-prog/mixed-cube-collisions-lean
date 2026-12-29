module

public import MixedCube.SwGoLanes
public import MixedCube.LiftBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Choosing a small part coprime to its complement -/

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
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}

def extracted (n g w : ℕ) := w ∣ n ∧ g ∣ w ∧ w.Coprime (n/w)

def partOf (n g : ℕ) := if h : ∃ w, extracted n g w then Nat.find h else 1

theorem extracted_exists (hn : 0 < n) (hg : g ∣ n) : ∃ w, extracted n g w := by
  obtain ⟨w,hw,ht,hc,_⟩ := Progressions.take_block hn hg
  exact ⟨w,hw,ht,hc⟩

theorem extracted_spec (hn : 0 < n) (hg : g ∣ n) : extracted n g (partOf n g) := by
  rw [partOf,dite_eq_left (extracted_exists hn hg)]
  exact Nat.find_spec _

theorem extracted_le (hn : 0 < n) (hg : g ∣ n) (ht : Thin V n) (hu : 0 ≤ U) (he : (g:ℝ) ≤ U) :
    (partOf n g:ℝ) ≤ U*V^2 := by
  obtain ⟨w,hw,ht',hc,hl⟩ := Progressions.block_price hn hu ht hg he
  rw [partOf,dite_eq_left (extracted_exists hn hg)]
  exact (Nat.cast_le.mpr (Nat.find_min' _ (show extracted n g w from ⟨hw,ht',hc⟩))).trans hl

theorem extracted_pos (hn : 0 < n) (hg : g ∣ n) : 0 < partOf n g :=
  Nat.pos_of_dvd_of_pos (extracted_spec hn hg).1 hn

theorem factor_extract (hn : 0 < n) (hg : g ∣ n) (ht : g = i*j) :
    ∃ b c, 0 < b ∧ 0 < c ∧ i*j*b = partOf n g ∧ n = i*j*b*c ∧ (i*j*b).Coprime c := by
  obtain ⟨hd,h₀,hc⟩ := extracted_spec hn hg
  obtain ⟨b,hb⟩ := h₀
  have hh : i*j*b = partOf n g := by rw [← ht,← hb]
  have hw := extracted_pos hn hg
  have hp := Nat.mul_div_cancel' hd
  refine ⟨b,n/partOf n g,?_,?_,hh,?_,?_⟩
  · exact Nat.pos_of_mul_pos_left (hw.trans_eq hb)
  · exact Nat.pos_of_mul_pos_left (hn.trans_eq hp.symm)
  · rw [hh,hp]
  rwa [hh]

end
end
end Collisions.Switch
