module

public import MixedCube.SwGoTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integrality and the fixed quotient in a single congruence -/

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

def polarity : Finset ℤ := {-1,1}

theorem polar (hs : σ₀ ∈ polarity) : σ₀ = -1 ∨ σ₀ = 1 := by simpa [polarity] using hs
theorem polar_sq (hs : σ₀ ∈ polarity) : σ₀*σ₀ = 1 := by
  rcases polar hs with rfl|rfl <;> norm_num

def jump (b c k l : ℕ) (σ : ℤ) := σ*((b:ℤ)*c-k*l)

theorem jump_iff (hs : σ₀ ∈ polarity) :
    Differs b c k l q r e σ₀ ↔ jump b c k l σ₀ = r*e*(q:ℤ) := by
  unfold Differs jump
  rcases polar hs with rfl|rfl <;> constructor <;> intro hh <;> linarith

theorem meets_iff (hs : σ₀ ∈ polarity) :
    Meets b w r e l c k (σ₀*y₁) ↔
      (r:ℤ)*e*w ∣ jump b c k l σ₀-r*e*(c:ℤ)*y₁ := by
  have he := ZMod.intCast_eq_intCast_iff_dvd_sub ((k:ℤ)*l)
    ((c:ℤ)*(b-σ₀*y₁*r*e)) (r*e*w)
  push_cast at he
  rw [Meets,Int.cast_mul,Int.cast_natCast,he]
  rcases polar hs with rfl|rfl
  · rw [← Int.dvd_neg]
    unfold jump;ring_nf
  unfold jump;ring_nf

theorem Differs.meets_iff (h : Differs b c k l q r e σ₀)
    (hs : σ₀ ∈ polarity) (hr : 0 < r) (he : 0 < e) :
    Meets b w r e l c k (σ₀*y₁) ↔ (q:ZMod w) = c*y₁ := by
  rw [Switch.meets_iff hs,(jump_iff hs).mp h,mul_assoc ((r:ℤ)*e) (c:ℤ),← mul_sub,
    mul_dvd_mul_iff_left (by positivity : (r:ℤ)*e ≠ 0),← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

theorem exists_differs (hs : σ₀ ∈ polarity) (hj : 0 < jump b c k l σ₀)
    (hm : Meets b w r e l c k (σ₀*y₁)) : ∃ q, Differs b c k l q r e σ₀ := by
  have hd : (r:ℤ)*e ∣ jump b c k l σ₀ := by
    have hh := (meets_iff hs).mp hm
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp
      ((dvd_mul_right ..).trans hh)
  obtain ⟨q,hq⟩ := hd
  have hp := pos_of_mul_pos_right (hj.trans_eq hq) (by positivity)
  exact ⟨q.natAbs,(jump_iff hs).mpr (by rw [Int.natAbs_of_nonneg hp.le,hq])⟩

end
end
end Collisions.Switch
