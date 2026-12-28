module

public import MixedCube.ModeCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Bounding the zero numerator by fixing the second column -/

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

def zeroKey (p : Atom × Atom) := (p.1.2,p.2.1)

def encode (τ : Tag) (p : ℕ × ℕ) := (τ.b p,τ.c p)

variable (h : MassData τ a N W Z n Atoms)
include h

theorem MassData.zero_eq (hp : p₁ ∈ zeroes τ a Atoms) :
    crossTerm τ p₁.1 p₁.2 = crossTerm τ p₁.2 p₁.1 :=
  sub_eq_zero.mp ((mul_eq_zero.mp (mem_filter.mp hp).2).resolve_left h.ne)

theorem MassData.zero_uniq (hp : p₁ ∈ zeroes τ a Atoms) (hq : p₂ ∈ zeroes τ a Atoms)
    (he : zeroKey p₁ = zeroKey p₂) (hi : encode τ p₁.1.1 = encode τ p₂.1.1) : p₁ = p₂ := by
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hl',_⟩ := mem_product.mp (mem_filter.mp hq).1
  obtain ⟨hs,hc⟩ := Prod.mk.inj he
  have hh := (h.col _ hl).ext (h.col _ hl') (congrArg Prod.fst hi) (congrArg Prod.snd hi)
  refine Prod.ext (Prod.ext hh hs) (Prod.ext hc ?_)
  refine (h.col _ hr).cancel (h.col _ hl) h.wn ?_
  have hi := h.zero_eq hq
  unfold crossTerm at hi
  rw [← hs,← hc,← hh] at hi
  exact (h.zero_eq hp).symm.trans hi

theorem MassData.zero_fibre (s : ℤ × ℕ × ℕ) :
    (((zeroes τ a Atoms).filter fun p => zeroKey p = s).card:ℝ) ≤ Z^2 := by
  let S := (zeroes τ a Atoms).filter fun p => zeroKey p = s
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hp').1
    have hh := (mem_band.mp (h.freq _ hl)).2
    have ht := h.div s.1 (by rw [← he];change p.1.2.natAbs ≤ _;omega)
      s.2 (by rw [← he];exact h.col _ hr)
    refine card_inj _ (fun p => encode τ p.1.1) ?_ ?_ ht ht
    · intro q hq
      obtain ⟨hq,heq⟩ := mem_filter.mp hq
      obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hq).1
      rw [← heq]
      exact (h.col _ hi).dvd (h.col _ hj) (mem_band.mp (h.freq _ hi)).1 (h.zero_eq hq)
    intro i hi j hj hij
    exact h.zero_uniq (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
  rw [show (zeroes τ a Atoms).filter (fun p => zeroKey p = s) = ∅ from
    not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  exact sq_nonneg _

theorem MassData.zero_card :
    ((zeroes τ a Atoms).card:ℝ) ≤ 8*Z^2*N^2*n := by
  have hs : ∀ i ∈ zeroes τ a Atoms, zeroKey i ∈ band n ×ˢ (box N ×ˢ box N) := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hi).1
    exact mem_product.mpr ⟨h.freq _ hl,(h.col _ hr).clean.1⟩
  refine (card_by _ hs (fun j _ => h.zero_fibre j)).trans ?_
  simp only [card_product,band_card,Nat.cast_mul,Nat.cast_ofNat]
  have hc := mul_self_le_mul_self (by positivity) (card_box h.np)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (by positivity)) (sq_nonneg _)).trans_eq (by ring)

end
end
end Collisions.Marked
