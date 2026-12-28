module

public import MixedCube.CountSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Removing the refined column index at divisor cost -/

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
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.related_card :
    ((related τ a Atoms).card:ℝ) ≤ 96*Z^2*N^4*(n:ℝ)^2 := by
  let S := (pairedAtoms Atoms).image fun p => (p,p)
  have he : related τ a Atoms ⊆ S ∪ special τ a Atoms := by
    intro z hz
    by_cases hh : z.1.1.2 = z.2.1.2
    · exact mem_union_left _ (mem_image.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,
        Prod.ext rfl (h.same hz hh)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,hh⟩)
  have hc : (S.card:ℝ) ≤ 64*Z^2*N^4*(n:ℝ)^2 := by
    have hu := h.toValid.card h.np
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    rw [pairedAtoms,card_product,Nat.cast_mul]
    refine (mul_self_le_mul_self (by positivity) hu).trans ?_
    have hl := one_le_pow₀ h.z (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ N^4*(n:ℝ)^2 by positivity)]
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le ..))) ?_
  rw [Nat.cast_add]
  refine (add_le_add hc h.special_card).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.hn
    (show 0 ≤ Z^2*N^2*(n:ℝ)^2 by positivity)]

theorem MassData.blocks (m : Mode) :
    (((bucket (pairedAtoms Atoms) (mode τ a) m).image fun p => p.1.1).card:ℝ) ≤ Z^2 := by
  let S := (bucket (pairedAtoms Atoms) (mode τ a) m).image fun p => p.1.1
  by_cases hs : S.Nonempty
  · obtain ⟨_,hs⟩ := hs
    obtain ⟨p,hp,_⟩ := mem_image.mp hs
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨hb,hc⟩ := h.product _ hl _ hr
    refine card_inj _ (encode τ) ?_ ?_ hb hc
    · intro col hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      obtain ⟨hq,he'⟩ := mem_filter.mp hq
      obtain ⟨hx,hy⟩ := mem_product.mp hq
      have hh := he'.trans he.symm
      simp only [mode,Prod.mk.injEq,sideU,sideV] at hh
      have hd := Nat.pos_of_dvd_of_pos (h.col _ hx).stripped.left
        (in_box (mem_product.mp (h.col _ hx).clean.1).1)
      have hd' := hh.1
      rw [mul_assoc,mul_assoc] at hd'
      rw [← hh.2.1,← Nat.eq_of_mul_eq_mul_left hd hd']
      exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right ..,
        (Nat.mul_pos (h.col _ hx).bp (h.col _ hy).bp).ne'⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right ..,
        (Nat.mul_pos (h.col _ hx).cp (h.col _ hy).cp).ne'⟩⟩
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (h.col _ (mem_product.mp (mem_filter.mp hi).1).1).ext
      (h.col _ (mem_product.mp (mem_filter.mp hj).1).1) (congrArg Prod.fst he)
      (congrArg Prod.snd he)
  change (S.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact sq_nonneg _

theorem MassData.energy_bound (S : Finset Mode) :
    ∑ y ∈ S, ((bucket (pairedAtoms Atoms) (mode τ a) y).card:ℝ)^2 ≤
      96*Z^4*N^4*(n:ℝ)^2 := by
  refine (buckets_bound _ _ _ _ (sq_nonneg Z) h.blocks).trans ?_
  exact (mul_le_mul_of_nonneg_left h.related_card (sq_nonneg Z)).trans_eq (by ring)

end
end
end Collisions.Marked
