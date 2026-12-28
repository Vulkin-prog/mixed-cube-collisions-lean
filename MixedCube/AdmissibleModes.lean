module

public import MixedCube.ColumnSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Checking the spectral ranges on every nonzero frequency -/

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

def envelope (N W : ℝ) := 2*W^2*N

theorem envelope_two (hw : 1 ≤ W) (hn : 2*W ≤ N) : 2 ≤ envelope N W := by
  unfold envelope
  have hp : 1 ≤ N := by linarith
  linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw (n:=2)) hp]

theorem Valid.side_u (h : Valid τ N W n Atoms) (hl : Modest W τ) (hw : 1 ≤ W)
    (hn : 2*W ≤ N) (hx : x₀ ∈ Atoms) (hy : y₀ ∈ Atoms) :
    2 ≤ (sideU τ x₀ y₀:ℝ) ∧ (sideU τ x₀ y₀:ℝ) ≤ envelope N W ^ 2 := by
  have hp : 0 ≤ N := by linarith
  rw [sideU,Nat.cast_mul,Nat.cast_mul,envelope]
  constructor
  · have hh : (1:ℝ) ≤ τ.D * (τ.c x₀.1:ℝ) := by
      exact_mod_cast Nat.mul_pos hl.dp (h.col _ hx).cp
    exact ((h.col _ hy).clow hp hl hn).trans (le_mul_of_one_le_left (by positivity) hh)
  calc
    _ ≤ W^4 * (2*N) * (2*N) := by
      exact mul_le_mul (mul_le_mul (hl.dl.trans (pow_le_pow_right₀ hw (by decide)))
        ((h.col _ hx).second_high hp) (by positivity) (by positivity))
        ((h.col _ hy).second_high hp) (by positivity) (by positivity)
    _ = _ := by ring

theorem Valid.side_v (h : Valid τ N W n Atoms) (hw : 1 ≤ W) (hn : 0 ≤ N)
    (hx : x₀ ∈ Atoms) (hy : y₀ ∈ Atoms) :
    1 ≤ (sideV τ x₀ y₀:ℝ) ∧ (sideV τ x₀ y₀:ℝ) ≤ envelope N W ^ 2 := by
  rw [sideV,Nat.cast_mul,envelope]
  refine ⟨by exact_mod_cast Nat.mul_pos (h.col _ hx).bp (h.col _ hy).bp,?_⟩
  have hh : 2*N ≤ 2*W^2*N :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ hw)) hn
  rw [sq (2*W^2*N)]
  exact mul_le_mul (((h.col _ hx).first_high hn).trans hh)
    (((h.col _ hy).first_high hn).trans hh) (by positivity) (by positivity)

theorem Valid.range (h : Valid τ N W n Atoms) (hl : Modest W τ) (hw : 1 ≤ W)
    (hn : 2*W ≤ N) (ha : |(a:ℝ)| ≤ W) (hh : (n:ℝ) ≤ H*N) (hj : 1 ≤ H)
    (hm : m₀ ∈ spectra τ a Atoms) :
    Fits (envelope N W) H m₀ := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have ht : 0 ≤ N := by linarith
  obtain ⟨hu,hU⟩ := h.side_u hl hw hn hx hy
  obtain ⟨hv,hV⟩ := h.side_v hw ht hx hy
  refine ⟨hu,hU,hv,hV,he,?_⟩
  change ((Marked.freq τ a x y).natAbs:ℝ) ≤ _
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Marked.freq,Int.cast_mul,Int.cast_sub,abs_mul]
  have hl' : |(crossTerm τ x y:ℝ) - crossTerm τ y x| ≤ 16*n*N^3 := by
    refine (abs_sub ..).trans ?_
    linarith only [h.cross_bound ht hl.gp hx hy,h.cross_bound ht hl.gp hy hx]
  have hw' := zero_lt_one.trans_le hw
  have hj' := zero_lt_one.trans_le hj
  calc
    _ ≤ W * (16*n*N^3) := mul_le_mul ha hl' (abs_nonneg _) hw'.le
    _ ≤ W^8 * (16*(H*N)*N^3) := by
      have hh' : W ≤ W^8 := by simpa using pow_le_pow_right₀ hw (show 1 ≤ 8 by decide)
      gcongr
    _ = _ := by unfold envelope;ring

end
end
end Collisions.Marked
