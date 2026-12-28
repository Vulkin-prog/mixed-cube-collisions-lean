module

public import MixedCube.ModeEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Off-diagonal pairs with the same refined spectral data -/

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

def ticket (c : (Atom × Atom) × (Atom × Atom)) := ((c.1.1.2,c.2.1.2),c.1.2)

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.identical (hp : c₃ ∈ special τ a Atoms) (hq : c₄ ∈ special τ a Atoms)
    (he : ticket c₃ = ticket c₄)
    (hi : encode τ c₃.1.1.1 = encode τ c₄.1.1.1) : c₃ = c₄ := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  obtain ⟨hs,ht⟩ := Prod.mk.inj hl
  obtain ⟨⟨hp₁,hp₂⟩,hp'⟩ := mem_related.mp (mem_filter.mp hp).1
  obtain ⟨⟨hq₁,hq₂⟩,hq'⟩ := mem_related.mp (mem_filter.mp hq).1
  have hh := (h.col _ hp₁.1).ext (h.col _ hq₁.1) (congrArg Prod.fst hi) (congrArg Prod.snd hi)
  have he' : c₃.1 = c₄.1 := Prod.ext (Prod.ext hh hs) hr
  refine Prod.ext he' (h.same (c₃:=(c₃.2,c₄.2)) (mem_related.mpr ⟨⟨hp₂,hq₂⟩,?_⟩) ht)
  exact hp'.symm.trans ((congrArg (refined τ a) he').trans hq')

theorem MassData.clash_fibre (s : (ℤ × ℤ) × Atom) :
    (((special τ a Atoms).filter fun c => ticket c = s).card:ℝ) ≤ Z^2 := by
  let S := (special τ a Atoms).filter fun c => ticket c = s
  by_cases hs : S.Nonempty
  · obtain ⟨c,hc⟩ := hs
    obtain ⟨hc',he⟩ := mem_filter.mp hc
    obtain ⟨⟨⟨hi,hj⟩,hk,_⟩,_⟩ := mem_related.mp (mem_filter.mp hc').1
    have hu := (mem_band.mp (h.freq _ hi)).2
    have hv := (mem_band.mp (h.freq _ hk)).2
    have ht := h.div (s.1.1-s.1.2)
      (by rw [← he];change (c.1.1.2-c.2.1.2).natAbs ≤ _;omega)
      s.2.1 (by rw [← he];exact h.col _ hj)
    refine card_inj _ (fun c => encode τ c.1.1.1) ?_ ?_ ht ht
    · intro z hz
      obtain ⟨hz,hez⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_filter.mp hz
      obtain ⟨⟨⟨hl,hr⟩,_⟩,_⟩ := mem_related.mp ha
      rw [← hez]
      exact (h.col _ hl).dvd (h.col _ hr) (sub_ne_zero.mpr hb) (h.balance ha)
    intro i hi j hj hij
    exact h.identical (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
  rw [show (special τ a Atoms).filter (fun c => ticket c = s) = ∅ from
    not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact sq_nonneg _

theorem MassData.special_card :
    ((special τ a Atoms).card:ℝ) ≤ 32*Z^2*N^2*(n:ℝ)^3 := by
  have hs : ∀ i ∈ special τ a Atoms, ticket i ∈ (band n ×ˢ band n) ×ˢ Atoms := by
    intro i hi
    obtain ⟨⟨⟨hl,hr⟩,hk,_⟩,_⟩ := mem_related.mp (mem_filter.mp hi).1
    exact mem_product.mpr ⟨mem_product.mpr ⟨h.freq _ hl,h.freq _ hk⟩,hr⟩
  refine (card_by _ hs (fun j _ => h.clash_fibre j)).trans ?_
  simp only [card_product,band_card,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.toValid.card h.np)
    (by positivity)) (sq_nonneg _)).trans_eq (by ring)

end
end
end Collisions.Marked
