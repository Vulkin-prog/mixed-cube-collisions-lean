module

public import MixedCube.ZeroCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Rigidity of two pairs at the same spectral coordinates -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}

def refined (τ : Tag) (a : ℤ) (p : Atom × Atom) := (mode τ a p,p.1.1)

def pairedAtoms (S : Finset Atom) := S ×ˢ S

def related (τ : Tag) (a : ℤ) (S : Finset Atom) :=
  (pairedAtoms S ×ˢ pairedAtoms S).filter fun z => refined τ a z.1 = refined τ a z.2

variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}

def special (τ : Tag) (a : ℤ) (S : Finset Atom) :=
  (related τ a S).filter fun z => z.1.1.2 ≠ z.2.1.2

theorem mem_related : c₃ ∈ related τ a Atoms ↔
    ((c₃.1.1 ∈ Atoms ∧ c₃.1.2 ∈ Atoms) ∧ c₃.2.1 ∈ Atoms ∧ c₃.2.2 ∈ Atoms) ∧
    refined τ a c₃.1 = refined τ a c₃.2 := by simp only [related,pairedAtoms,mem_filter,mem_product]

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.same_right (hp : p₁ ∈ pairedAtoms Atoms) (hq : p₂ ∈ pairedAtoms Atoms)
    (he : mode τ a p₁ = mode τ a p₂) (hi : p₁.1.1 = p₂.1.1) :
    p₁.2.1 = p₂.2.1 := by
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  have hh := h.col _ hl
  have hd := Nat.pos_of_dvd_of_pos hh.stripped.left (in_box (mem_product.mp hh.clean.1).1)
  simp only [mode,Prod.mk.injEq,sideU,sideV,← hi] at he
  exact (h.col _ hr).ext (h.col _ (mem_product.mp hq).2)
    (Nat.eq_of_mul_eq_mul_left hh.bp he.2.1)
    (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hh.cp) he.1)

theorem MassData.balance (hc : c₃ ∈ related τ a Atoms) :
    (c₃.1.1.2-c₃.2.1.2) * τ.slope c₃.1.1.1 * (bc τ c₃.1.2.1) =
      (c₃.1.2.2-c₃.2.2.2) * τ.slope c₃.1.2.1 * (bc τ c₃.1.1.1) := by
  obtain ⟨hi,he⟩ := mem_filter.mp hc
  obtain ⟨hl,hr⟩ := mem_product.mp hi
  obtain ⟨he,hc⟩ := Prod.mk.inj he
  have hd := h.same_right hl hr he hc
  have hi := congrArg (fun m : Mode => m.2.2) he
  simp only [mode,Marked.freq,crossTerm,← hc,← hd] at hi
  have hj := mul_left_cancel₀ h.ne hi
  rw [sub_mul,sub_mul,sub_mul,sub_mul]
  linarith only [hj]

theorem MassData.same (hc : c₃ ∈ related τ a Atoms) (he : c₃.1.1.2 = c₃.2.1.2) :
    c₃.1 = c₃.2 := by
  obtain ⟨hi,hj⟩ := mem_filter.mp hc
  obtain ⟨hl,hr⟩ := mem_product.mp hi
  obtain ⟨hp,hq⟩ := Prod.mk.inj hj
  have hd := h.same_right hl hr hp hq
  have hh := h.balance hc
  rw [he,sub_self,zero_mul,zero_mul,sub_mul,sub_mul] at hh
  have ht := sub_eq_zero.mp hh.symm
  obtain ⟨hu,hv⟩ := mem_product.mp hl
  exact Prod.ext (Prod.ext hq he) (Prod.ext hd
    ((h.col _ hv).cancel (h.col _ hu) h.wn ht))

end
end
end Collisions.Marked
