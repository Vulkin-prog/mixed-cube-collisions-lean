module

public import MixedCube.SpectralPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Ranges of the two quotients and of the integer slope -/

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
variable {neg : Bool} {A₀ : Mode → ℂ}
open FreeNumerator (cover cover_mem cover_pos)

theorem Column.first_high (h : Column τ N W col) (hn : 0 ≤ N) : (τ.b col:ℝ) ≤ 2*N :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
    ((mem_box hn).mp (mem_product.mp h.clean.1).1).2

theorem Column.second_high (h : Column τ N W col) (hn : 0 ≤ N) : (τ.c col:ℝ) ≤ 2*N :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
    ((mem_box hn).mp (mem_product.mp h.clean.1).2).2

theorem Column.base_high (h : Column τ N W col) (hn : 0 ≤ N) :
    (τ.e:ℝ)*τ.b col ≤ 2*N := by
  have he : τ.v * (τ.e * τ.b col) = col.1 := by rw [← mul_assoc,h.sub,h.first]
  have hv := Nat.pos_of_dvd_of_pos h.stripped.right (in_box (mem_product.mp h.clean.1).2)
  have hc : τ.e * τ.b col ≤ col.1 :=
    (Nat.le_mul_of_pos_left _ hv).trans_eq he
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr hc).trans ((mem_box hn).mp (mem_product.mp h.clean.1).1).2

theorem Column.slope_bound (h : Column τ N W col) (hn : 0 ≤ N) (hg : 0 < τ.g) :
    |(τ.slope col:ℝ)| ≤ 2*N := by
  have he : (τ.e:ℝ)*τ.b col-τ.c col = (τ.g:ℝ)*τ.slope col := by exact_mod_cast h.slope
  have hp : (1:ℝ) ≤ τ.g := by exact_mod_cast hg
  refine (le_mul_of_one_le_left (abs_nonneg _) hp).trans ?_
  rw [← Nat.abs_cast τ.g (R:=ℝ),← abs_mul,← he,abs_le]
  constructor
  · linarith [h.second_high hn,show 0 ≤ (τ.e:ℝ)*τ.b col by positivity]
  linarith [h.base_high hn,Nat.cast_nonneg (α:=ℝ) (τ.c col)]

theorem Column.bc_high (h : Column τ N W col) (hn : 0 ≤ N) :
    (bc τ col:ℝ) ≤ 4*N^2 := by
  rw [bc,Nat.cast_mul]
  exact (mul_le_mul (h.first_high hn) (h.second_high hn) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem Column.clow (h : Column τ N W col) (hn : 0 ≤ N) (hl : Modest W τ)
    (hw : 2*W ≤ N) : (2:ℝ) ≤ τ.c col := by
  have he : (τ.v:ℝ)*τ.c col = col.2 := by exact_mod_cast h.second
  have hp : 0 < (τ.v:ℝ) := by exact_mod_cast hl.vp
  apply le_of_mul_le_mul_left _ hp
  linarith [hl.vl,((mem_box hn).mp (mem_product.mp h.clean.1).2).1]

theorem Valid.cross_bound (h : Valid τ N W n Atoms) (hn : 0 ≤ N) (hg : 0 < τ.g)
    (hx : x₀ ∈ Atoms) (hy : y₀ ∈ Atoms) : |(crossTerm τ x₀ y₀:ℝ)| ≤ 8*n*N^3 := by
  have hu : |(x₀.2:ℝ)| ≤ n := by
    exact_mod_cast (show |x₀.2| ≤ (n:ℤ) by rw [← Int.natCast_natAbs];exact_mod_cast (mem_band.mp
      (h.freq _ hx)).2)
  simp only [crossTerm,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  exact (mul_le_mul (mul_le_mul hu ((h.col _ hx).slope_bound hn hg) (abs_nonneg _)
    (by positivity)) ((h.col _ hy).bc_high hn) (by positivity) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Marked
