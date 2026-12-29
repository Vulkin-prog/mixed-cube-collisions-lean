module

public import MixedCube.TrChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Low conductor restoration with the order of the maxima preserved -/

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

theorem Control.perturb (h₀ : Control X Y U A φ) (hx : Ambient X ε) (hy : Y ≤ 2*X) (hb : 0 ≤ B)
    (ht : ∀ q ∈ upto Y, ∀ c ∈ Classes q U, ∀ y : ℝ, 0 ≤ y → y ≤ X →
      ‖φ₁ y q c‖ ≤ ‖φ y q c‖ + (q.totient:ℝ)⁻¹ * B) :
    Control X Y U (A+(X^ε)^2*X^ε*B) φ₁ := by
  obtain ⟨E,hn,hs,hh⟩ := h₀
  refine ⟨fun q => E q+(q.totient:ℝ)⁻¹*B,fun q hq => add_nonneg (hn q hq) (by positivity),?_,?_⟩
  · rw [sum_add_distrib,← sum_mul]
    exact add_le_add hs (mul_le_mul_of_nonneg_right (phi_density hx hy) hb)
  intro q hq c hc y hl hu
  exact (ht q hq c hc y hl hu).trans (add_le_add (hh q hq c hc y hl hu) le_rfl)

theorem Control.restore (h₀ : Control X Y U A (response f W))
    (hx : Ambient X ε) (hy : Y ≤ 2*X) (hw : 1 ≤ W) (hb : 0 ≤ B)
    (ht : TwistBound f X Y W B) :
    Control X Y U (A+(X^ε)^2*X^ε*(W^2*B)) (response f 1) := by
  refine h₀.perturb hx hy (by positivity) ?_
  intro q hq c hc y hl hu
  have : NeZero q := ⟨(FreeNumerator.upto_pos hq).ne'⟩
  exact (error_change (mem_classes.mp hc).2.1 hw _).trans
    (add_le_add le_rfl (ht.term hw hb hq hl hu))

theorem response_one (hq : 0 < q) (hc : c.Coprime q) (f : Fn) (y : ℝ) :
    response f 1 y q c = ∑ n ∈ upto y, (f n:ℂ)*delta q c n := principal hq hc _

end
end
end Collisions.Transfer
