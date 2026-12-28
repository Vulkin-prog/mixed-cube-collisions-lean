module

public import MixedCube.ExtremeCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite reduction of Proposition 14.1 to two single-target dispersion estimates -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}

variable {r₁ r₂ r₃ r₄ r₅ r₆ : Side} {p p' p₁ p₂ p₃ p₄ p₀ p₅ : List Side}
    {k₀ l₁ : ℕ} {s₀ : ℝ}


theorem Packed.split (h : Packed X ε p) (hz : Zone X ε θ ω W Q)
    (hc : CentralPlan θ δ ρ ω) (hy : Prepared X ρ)
    (hξ : ξ ≤ 1/5000) (hw : W ≤ X^ξ) (hs : AboveEstimate X ε θ ω δ ξ)
    (hp : Split p) : InBudget p X ω W Q := by
  obtain ⟨a,r,b,hp,ht⟩ := hp
  have he := (power_perm hp).symm.trans h.mass
  rw [power_append,power_cons] at he
  have ha := h.group _ _ hp (by linarith [hz.small,ht.upper,ht.short])
  have hr := h.group [r] (a++b) (hp.trans List.perm_middle)
    (by rw [power_cons,power_nil];linarith [hz.small,ht.order,ht.upper])
  have hb₀ : p.Perm (b++(a++[r])) := by
    refine hp.trans (List.Perm.trans ?_ List.perm_append_comm)
    rw [List.append_assoc];exact .refl _
  have hb := h.group _ _ hb₀ (by linarith [hz.small,ht.long])
  rw [show totalPower b = 1-(totalPower a+r.power) by linarith] at hb
  rw [power_cons,power_nil,add_zero,product_single] at hr
  rw [InBudget,product_perm hp,product_append,productTest,← combine_assoc]
  rcases le_or_gt (totalPower a+r.power) (1/2+δ) with hl|hl
  · exact central_groups hz hc hy (hw.trans (hz.order hξ)) ha hr hb ht.long hl
      (by linarith [ht.short,ht.order]) (by linarith [ht.short])
  obtain ⟨J,hj,hv⟩ := h.free r (hp.mem_iff.mpr (by simp)) (by linarith [ht.short])
  rw [hv]
  exact above_groups hz (by linarith) hw hs ht hl ha hb hj

theorem finite_boxes (h : Packed X ε p) (hz : Zone X ε θ ω W Q)
    (hc : CentralPlan θ δ ρ ω) (hy : Prepared X ρ) (hr : Compares X ε)
    (hξ : ξ ≤ 1/5000) (hw : W ≤ X^ξ)
    (h₁ : ShortEstimate X ε θ ω ξ) (h₂ : AboveEstimate X ε θ ω δ ξ) :
    cost (productTest p) (X^ω) W Q ≤ X^(1-ω/3) := by
  rcases choose_groups h with h'|⟨a,r,hp,hf⟩|⟨a,r,s,t,hp,ht,hm⟩|h'
  · exact h.short hz (by linarith) hw h₁ h'
  · exact h.long hz hp hf
  · exact h.three hz hr hp ht hm
  exact h.split hz hc hy hξ hw h₂ h'

end
end
end Collisions.Progressions
