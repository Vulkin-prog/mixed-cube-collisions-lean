module

public import MixedCube.TrEdgeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single majorant for all endpoints and all classes at a modulus -/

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

/-- The order of the quantifiers places both maxima inside the sum. -/
def Control (X Y U B : ℝ) (φ : ℝ → ℕ → ℕ → ℂ) :=
  ∃ E : ℕ → ℝ, (∀ q ∈ upto Y, 0 ≤ E q) ∧ (∑ q ∈ upto Y, E q) ≤ B ∧
    ∀ q ∈ upto Y, ∀ c ∈ Classes q U, ∀ y : ℝ, 0 ≤ y → y ≤ X → ‖φ y q c‖ ≤ E q

theorem Control.mono (hc : Control X Y U B φ) (hu : V ≤ U) (hb : B ≤ C) :
    Control X Y V C φ := by
  obtain ⟨E,hn,hs,hh⟩ := hc
  exact ⟨E,hn,hs.trans hb,fun q hq c hi => hh q hq c (class_mono hu hi)⟩

theorem Control.replace (hc : Control X Y U B φ) (hb : B ≤ C)
    (ht : ∀ q ∈ upto Y, ∀ c ∈ Classes q U, ∀ y : ℝ, 0 ≤ y → y ≤ X →
      ‖φ₁ y q c‖ ≤ ‖φ y q c‖) : Control X Y U C φ₁ := by
  obtain ⟨E,hn,hs,hh⟩ := hc
  exact ⟨E,hn,hs.trans hb,fun q hq c hi y hl hu =>
    (ht q hq c hi y hl hu).trans (hh q hq c hi y hl hu)⟩

theorem SetUp.controls (h₀ : SetUp X ε η μ ν ω z ρ u k)
    [Fintype ι] (hi : Fintype.card ι ≤ k)
    (hw : X^ν ≤ W) (hW : W ≤ X^(2*ν)) (ha : ∀ i, Plain X (a₀ i)) :
    Control X (level X η) (X^(ω/2)) (X^(1-u/3)) (response (∏ i, a₀ i) W) := by
  have hp := h₀.xp
  refine ⟨fun q => wholePrice X (X^(ω/2)) W ρ (steps X u) a₀ q +
    2*edgeCost (X^(1-u)) ((X^ε)^(2*k)) q,fun _ _ => add_nonneg (whole_nn ..)
      (mul_nonneg (by norm_num) (edge_nn (by positivity) (by positivity) _)),?_,?_⟩
  · rw [sum_add_distrib]
    refine (add_le_add (h₀.all_whole hi hw hW ha) h₀.all_edge).trans ?_
    exact ((h₀.pair (h₀.pow _) (h₀.pow _)).weaken h₀.one
      (by rw [max_eq_right (by linarith [h₀.rate])];linarith [h₀.tiny,h₀.pos])).le
  intro q hq c hc y hl hy
  exact prefix_cost h₀.toAmbient h₀.mesh hi ha hl hy
    (FreeNumerator.upto_pos hq) hc _

end
end
end Collisions.Transfer
