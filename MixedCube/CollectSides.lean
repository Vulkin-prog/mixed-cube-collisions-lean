module

public import MixedCube.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Quantifying the cost of collecting an arbitrary number of short variables -/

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


theorem collect (hx : Ambient X ξ) (h : ∀ r ∈ p, SideOK X ξ r)
    (ht : totalPower p ≤ 1) (hl : (p.length:ℝ)*ξ ≤ 1) :
    Strip (productTest p) (X^totalPower p) (X^(totalPower p+p.length*ξ)) (X^(2*(p.length:ℝ)*ξ)) := by
  have hp := hx.xp
  induction p with
  | nil => simpa [productTest] using Strip.one
  | cons r p ih =>
    obtain ⟨hr,h⟩ := List.forall_mem_cons.mp h
    rw [power_cons] at ht
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hl
    have hs := ih h (by linarith [hr.pos]) (by linarith [hx.pos])
    have hτ (n : ℕ) (hn : (n:ℝ) ≤ 2*X^r.power * X^(totalPower p+p.length*ξ)) : tau n ≤ X^ξ :=
      hx.tau_cover ⟨by positivity,hn.trans
        (((hx.c2.mul (hx.pow _) hp).mul (hx.pow _) hp).le)⟩ (by linarith)
    have hh := hr.weights.mul hs (by positivity) (by positivity) (by positivity) (by positivity) hτ
    rw [productTest,power_cons,List.length_cons,Nat.cast_succ]
    refine hh.enlarge (Real.rpow_add hp _ _).le ?_ ?_
    · exact (((hx.c2.mul (hx.pow _) hp).mul (hx.pow _) hp).weaken hx.one (by ring_nf;exact le_rfl)).le
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    exact hx.order (by ring_nf;exact le_rfl)

structure Packed (X ε : ℝ) (p : List Side) : Prop where
  mass : totalPower p = 1
  pos : ∀ r ∈ p, 0 ≤ r.power
  free : ∀ r ∈ p, 16/100 ≤ r.power → IntervalSide X r
  group : ∀ a b, p.Perm (a++b) → totalPower a ≤ 1-ε → GroupAt (productTest a) X ε (totalPower a)

theorem Rectangle.packed (h : Rectangle X ξ p) (hx : Ambient X ξ) (he : ε ≤ 1)
    (hl : 2*(p.length:ℝ)*ξ ≤ ε) : Packed X ε p := by
  refine ⟨h.mass,fun r hr => (h.ok _ hr).pos,fun r hr => (h.ok _ hr).free,?_⟩
  intro a b hp ht
  have ha (r) (hr : r ∈ a) := h.ok r (hp.mem_iff.mpr (List.mem_append_left b hr))
  have hk : (a.length:ℝ) ≤ p.length := by
    exact_mod_cast (show a.length ≤ p.length by rw [hp.length_eq,List.length_append];omega)
  have hc := mul_le_mul_of_nonneg_right hk hx.pos.le
  have ht' : 0 ≤ ε := (by have := hx.pos;positivity : (0:ℝ) ≤ 2*p.length*ξ).trans hl
  have hh := collect hx ha (by linarith) (by nlinarith [hx.pos,Nat.cast_nonneg (α:=ℝ) a.length])
  refine ⟨power_nn (fun r hr => (ha _ hr).pos),ht,hh.enlarge le_rfl (hx.order ?_) (hx.order ?_)⟩
  · nlinarith [hx.pos,Nat.cast_nonneg (α:=ℝ) a.length]
  linarith

end
end
end Collisions.Progressions
