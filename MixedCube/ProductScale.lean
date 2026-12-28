module

public import MixedCube.PowerBand
public import MixedCube.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two collected groups in the polynomial range -/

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


/-- A dyad at the indicated exponent, after the exact subdivision of a group. -/
def Near (X ε t M : ℝ) := Between X M (t-ε) (t+ε)

def Chunk (P : Test) (X ε t : ℝ) :=
  Strip P (X^(t-2*ε)) (X^(t+4*ε)) (X^(3*ε))

def Balanced (P : Test) (X ε : ℝ) :=
  ∃ (P₁ P₂ : Test) (t : ℝ), P = combine P₁ P₂ ∧ 1/5000 ≤ t ∧ t ≤ 1-1/5000 ∧
    Chunk P₁ X ε t ∧ Chunk P₂ X ε (1-t)

theorem Chunk.twist (h : Chunk P X ε t₁) (χ : DC d) : Chunk (twisted P χ) X ε t₁ :=
  Strip.twist h χ

theorem Balanced.twist (h : Balanced P X ε) (χ : DC d) : Balanced (twisted P χ) X ε := by
  obtain ⟨P₁,P₂,t,rfl,hl,hr,h₁,h₂⟩ := h
  exact ⟨_,_,t,combine_twist ..,hl,hr,h₁.twist χ,h₂.twist χ⟩

theorem Near.strip (h : Near X ε t₁ M) (hx : Ambient X ε) (hf : Point M (X^ε) F) :
    Strip (onSet (box M) F) (X^(t₁-ε)) (X^(t₁+2*ε)) (X^ε) :=
  (Strip.of_point h.high.nn hf).enlarge h.low
    ((hx.c2.mul h.high hx.xp).weaken hx.one (by linarith)).le le_rfl

theorem Near.chunk (h : Near X ε t₁ M) (hx : Ambient X ε) (hf : Point M (X^ε) F) :
    Chunk (onSet (box M) F) X ε t₁ :=
  (h.strip hx hf).enlarge (hx.order (by linarith [hx.pos]))
    (hx.order (by linarith [hx.pos])) (hx.order (by linarith [hx.pos]))

theorem Near.join (h : Near X ε t₁ M) (h' : Near X ε t₂ N) (hx : Ambient X ε)
    (ht : t₁+t₂ ≤ 1) (hf : Point M (X^ε) F) (hg : Point N (X^ε) G) :
    Chunk (pair M N F G) X ε (t₁+t₂) := by
  have hp := hx.xp
  have hτ (n : ℕ) (hn : (n:ℝ) ≤ X^(t₁+2*ε)*X^(t₂+2*ε)) : tau n ≤ X^ε :=
    hx.tau_cover ⟨by positivity,hn.trans ((hx.pow _).mul (hx.pow _) hp).le⟩
      (by linarith [hx.small])
  have hs := (h.strip hx hf).mul (h'.strip hx hg) (by positivity) (by positivity)
    (by positivity) (by positivity) hτ
  rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp] at hs
  unfold Chunk pair
  convert hs using 2 <;> ring_nf

theorem pair_balanced (hx : Ambient X ε) (ht : 1/5000 ≤ t₁) (ht' : t₁ ≤ 1-1/5000)
    (hm : Near X ε t₁ M) (hn : Near X ε (1-t₁) N) (hf : Point M (X^ε) F)
    (hg : Point N (X^ε) G) : Balanced (pair M N F G) X ε :=
  ⟨_,_,t₁,rfl,ht,ht',hm.chunk hx hf,hn.chunk hx hg⟩

end
end
end Collisions.Progressions
