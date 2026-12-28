module

public import MixedCube.AboveInputs
public import MixedCube.LongGroup
public import MixedCube.ThreeGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Evaluating the short, long and three-interval selections -/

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


def InBudget (p : List Side) (X ω W Q : ℝ) :=
  cost (productTest p) (X^ω) W Q ≤ X^(1-ω/3)

theorem Packed.short (h : Packed X ε p) (hz : Zone X ε θ ω W Q)
    (hξ : ξ ≤ 1/10) (hw : W ≤ X^ξ) (hs : ShortEstimate X ε θ ω ξ)
    (hp : ShortPart p) : InBudget p X ω W Q := by
  obtain ⟨a,b,hp,hl,hr⟩ := hp
  have he := (power_perm hp).symm.trans h.mass
  rw [power_append] at he
  have hp' := hp.trans List.perm_append_comm
  have ha := h.group a b hp (by linarith [hz.small])
  have hb := h.group b a hp' (by linarith [hz.small])
  rw [show totalPower b = 1-totalPower a by linarith] at hb
  rw [InBudget,product_perm hp',product_append]
  exact two_groups hz hb ha fun _ _ _ _ hm hn hf hg => short_dyads hz hξ hw hs hl hr hm hn hf hg

theorem Packed.long (h : Packed X ε p) (hz : Zone X ε θ ω W Q)
    (hp : p.Perm (p₁++[r₁])) (hf : 495/1000 ≤ r₁.power) : InBudget p X ω W Q := by
  have he := (power_perm hp).symm.trans h.mass
  simp only [power_append,power_cons,power_nil,add_zero] at he
  have ha := h.group _ _ hp (by linarith [hz.small])
  rw [show totalPower p₁ = 1-r₁.power by linarith] at ha
  obtain ⟨J,hj,hv⟩ := h.free r₁ (hp.mem_iff.mpr (by simp)) (by linarith)
  rw [InBudget,product_perm hp,product_append,product_single,hv]
  exact long_group hz hf hj ha

theorem Packed.three (h : Packed X ε p) (hz : Zone X ε θ ω W Q) (hc : Compares X ε)
    (hp : p.Perm (p₁++[r₁,r₂,r₃])) (ht : Tiny p₁) (hm : Major [r₁,r₂,r₃]) :
    InBudget p X ω W Q := by
  have he := (power_perm hp).symm.trans h.mass
  simp only [power_append,power_cons,power_nil,add_zero] at he
  unfold Tiny at ht
  have ha := h.group _ _ hp (by linarith [hz.small])
  simp [Major] at hm
  obtain ⟨I,hi,hu⟩ := h.free r₁ (hp.mem_iff.mpr (by simp)) (by linarith)
  obtain ⟨J,hj,hv⟩ := h.free r₂ (hp.mem_iff.mpr (by simp)) (by linarith)
  obtain ⟨K,hk,hw⟩ := h.free r₃ (hp.mem_iff.mpr (by simp)) (by linarith)
  rw [InBudget,product_perm hp,product_append,productTest,productTest,product_single,
    hu,hv,hw,← combine_assoc (onSet I 1)]
  exact three_group hz hc hi hj hk (by linarith [ha.lower]) ht.le ha

end
end
end Collisions.Progressions
