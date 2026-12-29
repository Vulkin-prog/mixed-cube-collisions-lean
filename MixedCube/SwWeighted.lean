module

public import MixedCube.SwMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Total second moment after modulus switching -/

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

def Allowed (E L : ℝ) (b r : ℕ) (p : ℕ × ℕ) :=
  p ∈ box E ×ˢ box L ∧ b.Coprime r ∧ p.2.Coprime (r*p.1)

namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h


theorem matrix (hr : r ∈ upto R) (hi : Row H I) (hs : ∀ p ∈ S₂, Allowed E L b r p)
    (o t : ℤ) :
    Bound C I b w r (wheel R E w) (mark C K) o a₁ t S₂ (10*C^2/(mark C K)/E)
      (X^(2*s-l'-380*ppm)) := by
  rintro ⟨e,l⟩ hp ⟨f,m⟩ hq
  obtain ⟨hp',hb,hl⟩ := hs _ hp
  obtain ⟨hq',_,hm⟩ := hs _ hq
  obtain ⟨he,hl'⟩ := mem_product.mp hp'
  obtain ⟨hf,hm'⟩ := mem_product.mp hq'
  let j₁ := link (boxed h.ep.le he).1 (boxed h.ep.le hf).1 (boxed h.lp.le hl').1 (boxed h.lp.le hm').1
  have hh : Matchup X ε ξ s l' C K L R H E w t₂ a₁ r j₁ := ⟨h,he,hf,hl',hm',hr⟩
  exact hh.entry hi hb hl hm o t

theorem weighted (hi : Row H I) (hs : ∀ r ∈ upto R, ∀ p ∈ S₄ r, Allowed E L b r p)
    (ha : ∀ r ∈ upto R, ∀ p ∈ S₄ r, ‖A₄ r p‖ ≤ 1) (o t : ℤ) :
    ∑ r ∈ upto R, (r:ℝ) * square C w r (wheel R E w) (mark C K)
      (piece I (S₄ r) (A₄ r) b w r o a₁ t) ≤ X^(2*s+l'-3300*ξ) := by
  have hp := h.xp
  have he := h.ep
  have hu := h.slack
  have hd : 0 ≤ 10*C^2/(mark C K)/E := by positivity
  have hf : 0 ≤ X^(2*s-l'-380*ppm) := by positivity
  have hh := charge h.toBudget h.fine h.rSize.nn he.le h.lp.le h.hSize.nn hi h.smallL h.cut h.smallProd hd hf
  have hv := hh.trans (add_le_add h.price_diag h.price_live)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+(w:ℝ))).trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun r hr => (h.matrix hr hi (hs r hr) o t).dominate (ha r hr)
      (fun p hh' => (hs r hr p hh').1) hd hf
  have hc := h.fine.pair h.c1 h.wp'
  have hb := h.fine.pair (h.pow (2*s+l'-3400*ξ)) (h.pow (2*s+l'-3400*ξ))
  exact ((hc.mul hb hp).weaken h.one (by
    rw [max_eq_right (by positivity : 0 ≤ 60*ξ),max_self];linarith [h.gap])).le

end Deck

end
end
end Collisions.Switch
