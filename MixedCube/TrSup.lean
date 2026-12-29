module

public import MixedCube.TrIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Interval suprema inside the sum, with both endpoints chosen freely -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}

def spans (X : ℝ) : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ X}

def intervalSup (X : ℝ) (g : ℝ → ℝ → ℝ) :=
  sSup ((fun w : ℝ × ℝ => g w.1 w.2) '' spans X)

theorem intervalSup_le (hx : 0 ≤ X) (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ X → g₀ s t ≤ B) :
    intervalSup X g₀ ≤ B := by
  refine csSup_le ⟨_,⟨(0,0),⟨le_rfl,le_rfl,hx⟩,rfl⟩⟩ ?_
  rintro _ ⟨w,⟨hl,hm,hu⟩,rfl⟩
  exact h _ _ hl hm hu

theorem le_intervalSup (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ X → g₀ s t ≤ B)
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ X) :
    g₀ s t ≤ intervalSup X g₀ := by
  refine le_csSup ⟨B,?_⟩ ⟨(s,t),⟨hs,ht,hu⟩,rfl⟩
  rintro _ ⟨w,⟨hl,hm,hh⟩,rfl⟩
  exact h _ _ hl hm hh

def localRatio (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (X δ : ℝ) (q c : ℕ) :=
  intervalSup X fun s t => ψ s t q c / (X^(1-δ)+(t-s))

def maximal (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) (X η δ : ℝ) :=
  ∑ q ∈ upto (level X η), ⨆ c : ℕ, if c ∈ Classes q (X^δ) then localRatio ψ X δ q c else 0

theorem Prefix.ratio (hf : Prefix φ ψ) (hx : 0 < X) (hn : 0 ≤ E)
    (he : ∀ y : ℝ, 0 ≤ y → y ≤ X → ‖φ y q c‖ ≤ E) (δ : ℝ) :
    localRatio ψ X δ q c ≤ 2*E/X^(1-δ) := by
  refine intervalSup_le hx.le ?_
  intro s t hs ht hu
  rw [hf s t ht]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (le_add_of_nonneg_right (sub_nonneg.mpr ht))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he t (hs.trans ht) hu) (he s hs (ht.trans hu)))

theorem Control.maximal (h₀ : Control X (level X η) (X^δ) A φ)
    (hx : 0 < X) (hf : Prefix φ ψ) :
    maximal ψ X η δ ≤ 2*A/X^(1-δ) := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine le_trans (b:=∑ q ∈ upto (level X η), 2*E q / X^(1-δ)) (sum_le_sum ?_) ?_
  · intro q hq
    have hp := hn q hq
    refine ciSup_le fun c => ?_
    split
    · next hc => exact hf.ratio hx hp (hh q hq c hc) _
    positivity
  rw [← sum_div,← mul_sum]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem Control.reduce (h₀ : Control X Y U A φ) (hx : x ≤ X) (hy : y ≤ Y)
    (hu : V ≤ U) (ha : A ≤ B) :
    Control x y V B φ := by
  have ht : upto y ⊆ upto Y := Ioc_subset_Ioc le_rfl (Nat.floor_mono hy)
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine ⟨E,fun q hq => hn q (ht hq),?_,fun q hq c hc t hl hr =>
    hh q (ht hq) c (class_mono hu hc) t hl (hr.trans hx)⟩
  exact (sum_le_sum_of_subset_of_nonneg ht (fun q hq _ => hn q hq)).trans (hs.trans ha)

end
end
end Collisions.Transfer
